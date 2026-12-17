"""A physical B increment, full equality test, conditional write and reread."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.balances.watch_head_balances import Counts, PERIOD, decode, seed as amounts

MEETING = 1052
WRITE = 1046
ANSWER = 1049


def _byte(above, end):
    w = above << 8
    for i in range(7, -1, -1):
        w |= ((end ^ ((w >> 1) | (w >> 2))) & (1 << i))
    return w & 255


_INVERSE = tuple(bytes(_byte(p, b) for b in range(256)) for p in range(4))


def rewind(word, width):
    """Right-to-left inverse compiler, only used before the first tick."""
    buf = bytearray(word.to_bytes((width+7)//8, "big"))
    for _ in range(PERIOD):
        high = 0
        for i in range(len(buf)):
            high = buf[i] = _INVERSE[high & 3][buf[i]]
    return int.from_bytes(buf, "big")


@dataclass(frozen=True)
class Case:
    a: int
    b: int
    x: int
    y: int
    z: int = 0

    def __post_init__(self):
        if self.a < 1 or self.a % 2 != 1 or self.b < self.a-1:
            raise ValueError("A must be positive odd and initial B must be at least A-1")
        if any(i not in (0, 1) for i in (self.x, self.y, self.z)):
            raise ValueError("use bits for X, Y and Z")

    @property
    def before(self):
        q, _, _, u, w = self.after.prior()
        return Counts(self.a, self.b, q, 1, u, w)

    @property
    def after(self):
        return Counts(self.a, self.b+1)

    @property
    def equal(self):
        return int(self.a == self.b+1)

    @property
    def start(self):
        return self.after.left + 2102

    @property
    def contact(self):
        return PERIOD + 981 + 1024*(self.a-1)

    @property
    def word(self):
        return 0x38300 + 2*self.x + 4*self.y + (self.z ^ (self.x & self.y))

    def edits(self):
        result = {
            "compare": (self.contact, MEETING),
            "x": (self.contact+10, WRITE),
            "y": (self.contact+10, WRITE+1),
        }
        if self.equal:
            result["b"] = (PERIOD, self.after.right-15)
        return result


@lru_cache(maxsize=32)
def seed(c):
    """Compile only a finite patch and retain zero on both sides."""
    high = amounts(c.after).data[-23:]
    width = c.after.right+6-c.start
    target = c.word | (int(high[::-1], 2) << (width-23))
    init = rewind(target, width)
    patch = f"{init:0{width}b}"[::-1]
    if patch[-23:] != amounts(c.before).data[-23:]:
        raise AssertionError("header inverse mismatch")
    lo = c.before.left
    return Row("1" + "0"*(c.start-PERIOD-lo-1) + patch, lo)


def replay(c, *, flip=None, backend="auto"):
    if flip is not None and flip not in c.edits():
        raise ValueError("choose a record, the comparison or the newly written B on a tie")
    row = seed(c)
    t = c.contact
    radius = max(-row.start, row.start+len(row.data)-1)
    # A flip affecting the count header intentionally invalidates its later state.
    bound = PERIOD if flip == "b" else t+14
    counts = [(k, -radius-k, 2*(radius+k)+1) for k in range(0, bound+1, PERIOD)]
    windows = counts + [(k, MEETING-1, 3) for k in range(PERIOD, t)]
    windows += [(t, 1035, 30), (t+10, WRITE-1, 9), (t+14, ANSWER, 1)]
    windows.sort()
    used, raw = sample(row, windows, backend, flip=c.edits().get(flip))
    obs = dict(zip(windows, raw))
    expected = c.before
    for key in counts:
        current = Row(obs[key], key[1])
        if decode(current) != expected or current.start+current.data.index("1") != expected.left:
            raise AssertionError(("amounts", key[0], decode(current), expected))
        if current.start+current.data.rindex("1") != expected.right+5:
            raise AssertionError(("rightmost", key[0]))
        if key[0] == PERIOD:
            if expected != c.after:
                raise AssertionError("wrong operation")
            low = c.start-current.start
            segment = current.data[low:expected.right-17-current.start]
            if len(segment) < 18 or int(segment[::-1], 2) != c.word:
                raise AssertionError("bad receiver or obstructed path")
        expected = expected.step()
    r = c.equal ^ int(flip == "b")
    if any(obs[k, MEETING-1, 3] != "000" for k in range(PERIOD, t-1)):
        raise AssertionError("early contact")
    if obs[t-1, MEETING-1, 3] != f"10{r}":
        raise AssertionError("wrong first contact")
    inp = obs[t, 1035, 30]
    if inp[:3] != f"{c.z}{c.x}{c.y}" or inp[17] != str(1-r):
        raise AssertionError(("meeting", inp))
    address = r ^ int(flip == "compare")
    x, y = c.x ^ (1-address), c.y ^ address
    saved = obs[t+10, WRITE-1, 9]
    if saved[:3] != f"{c.z}{x}{y}":
        raise AssertionError(("wrong record written", saved))
    output = int(obs[t+14, ANSWER, 1])
    if flip not in ("b", "compare"):
        selected = (y ^ (flip == "y")) if r else (x ^ (flip == "x"))
        if saved[4] != str(r) or output != (c.z ^ 1 ^ selected):
            raise AssertionError(("incorrect read", output, saved, r))
    return used, (address, x, y, output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("a", "b", "x", "y"):
        parser.add_argument(key, type=int)
    parser.add_argument("--z", type=int, default=0)
    parser.add_argument("--flip", choices=("b", "compare", "x", "y"),
                        help="one diagnostic edit after observing the selected tick")
    args = parser.parse_args()
    try:
        case = Case(args.a, args.b, args.x, args.y, args.z)
        engine, (address, x, y, output) = replay(case, flip=args.flip)
    except ValueError as exc:
        parser.error(str(exc))
    print(engine, "diagnostic" if args.flip else "ordinary")
    if args.flip:
        tick, site = case.edits()[args.flip]
        print(f"edit at tick {tick}, site {site}")
    print(f"tick 0       A={case.a} B={case.b}")
    print(f"tick 512     A={case.a} B={case.b+1}")
    print(f"tick {case.contact:<7} X={case.x} Y={case.y} choose={'XY'[address]}")
    print(f"tick {case.contact+10:<7} X={x} Y={y}")
    print(f"tick {case.contact+14:<7} site {ANSWER} = {output}")
