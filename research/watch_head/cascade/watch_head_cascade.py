"""Increment B, compare against A, change U or V, compare again and write."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.balances.watch_head_balances import PERIOD, decode, seed as amounts
from research.watch_head.compare.watch_head_compare import Case as Source, _INVERSE, rewind

ORIGIN = 1024


def _advance(w, ticks):
    for _ in range(ticks):
        w ^= (w >> 1) | (w >> 2)
    return w


def _wind(word, width, ticks, guard):
    high = _advance(guard, ticks)
    size = (width+guard.bit_length()+7)//8
    buf = bytearray((word | (high << width)).to_bytes(size, "big"))
    for _ in range(ticks):
        past = 0
        for i in range(size):
            past = buf[i] = _INVERSE[past & 3][buf[i]]
    init = int.from_bytes(buf, "big")
    if init >> width != guard:
        raise AssertionError("wrong upper inverse")
    return init & ((1 << width)-1)


@lru_cache(maxsize=64)
def _receiver(width, flight, x, k):
    # There is no address, gap, amount comparison or result input here.
    lower = _wind(0x202c1+k, width, 11, 18281+2*x)
    return _wind(lower, width, flight, 0x38301+2*x)


@dataclass(frozen=True)
class Input:
    delay: int
    gap: int
    u: int
    d: int
    x: int = 1
    k: int = 1

    def __post_init__(self):
        if min(self.delay, self.gap, self.d) < 0 or self.d > self.u:
            raise ValueError("use nonnegative delay, gap and lengths with d ≤ u")
        if self.x not in (0, 1) or self.k not in (0, 1):
            raise ValueError("use bits for x and k")

    @property
    def counts(self):
        a = 2*(self.delay+self.u)+1
        return Source(a, a+self.gap-1, self.x, 0, 1)

    @property
    def first_time(self):
        return PERIOD+981+2048*self.delay

    @property
    def second_time(self):
        return self.first_time+11+22+2048*self.d

    @property
    def right(self):
        return ORIGIN+22+2048*self.u

    @property
    def left(self):
        return ORIGIN-22-2048*self.d

    @property
    def source(self):
        return self.right-11-(self.first_time-PERIOD)

    @property
    def bottom(self):
        return self.left-17-11-(self.first_time-PERIOD)

    def edits(self):
        t = self.first_time
        result = {
            "control": (t, self.right+6),
            "x": (t+10, self.right),
            "y": (t+10, self.right+1),
        }
        if self.gap == 0:
            result["b"] = (PERIOD, self.counts.after.right-15)
        return result


@lru_cache(maxsize=64)
def seed(c):
    """Compile the complete row before any observed ticks."""
    width = c.source-c.bottom
    total = c.counts.after.right+6-c.bottom
    reg = _receiver(width, c.first_time-PERIOD, c.x, c.k)
    target = reg | ((0x38301+2*c.x) << width)
    high = amounts(c.counts.after).data[-23:]
    target |= int(high[::-1], 2) << (total-23)
    compiled = f"{rewind(target,total):0{total}b}"[::-1]
    if compiled[-23:] != amounts(c.counts.before).data[-23:]:
        raise AssertionError("wrong initial address")
    lo = c.counts.before.left
    return Row("1"+"0"*(c.bottom-PERIOD-lo-1)+compiled, lo)


def observe(row, radius, horizon, origin=ORIGIN):
    """A fixed local filter followed by two nearest-one searches."""
    if horizon not in (1, 11) or radius < 1:
        raise ValueError("the two observation horizons are 11 and 1")
    start = origin-radius-horizon
    stop = origin+radius+horizon+1
    if start < row.start or stop > row.start+len(row.data):
        raise ValueError("short observation window")
    raw = row.data[start-row.start:stop-row.start]
    proj = _advance(int(raw[::-1], 2), horizon)
    mask = (1 << (2*radius+1))-1
    s = f"{proj & mask:0{2*radius+1}b}"[::-1]
    a = s[radius:].index("1")
    b = s[:radius+1][::-1].index("1")
    if a % 2048 not in range(22, 26) or b % 2048 != 22:
        raise ValueError("no meter at this phase")
    u, d = a//2048, b//2048
    j = origin+22+2048*u-horizon
    return 4*u+1+row[j+1], 4*d+1-row[j+2]


@dataclass(frozen=True)
class Trace:
    address: int
    old: tuple
    new: tuple
    equal: int
    write: tuple


def replay(c, *, flip=None, backend="auto"):
    if flip is not None and flip not in c.edits():
        raise ValueError("flip control, x, y, or the B site on a tie")
    row = seed(c)
    a, b = c.first_time, c.second_time
    radius = max(-row.start, row.start+len(row.data)-1)
    sizes = [(t, -radius-t, 2*(radius+t)+1) for t in (0, PERIOD, a, a+10)]
    windows = sizes + [(t, c.right+5, 3) for t in range(PERIOD, a)]
    windows += [(a+11, c.left-17, c.right-c.left+22)]
    windows += [(t, ORIGIN-1, 3) for t in range(a+11, b)]
    windows += [(b, ORIGIN-17, 18), (b+10, ORIGIN-7, 4)]
    windows.sort()
    used, raw = sample(row, windows, backend, flip=c.edits().get(flip))
    obs = dict(zip(windows, raw))
    initial, post, gate, out = (Row(obs[w], w[1]) for w in sizes)
    if decode(initial) != c.counts.before or decode(post) != c.counts.after:
        raise AssertionError("wrong balance increment")
    r = int(c.gap == 0) ^ (flip == "b")
    if any(obs[t, c.right+5, 3] != "000" for t in range(PERIOD, a-1)):
        raise AssertionError("early first contact")
    if obs[a-1, c.right+5, 3] != f"10{r}" or gate[c.right+6] != (1 ^ r):
        raise AssertionError("first comparison")
    r ^= flip == "control"
    x, y = c.x ^ (1-r), r
    if (out[c.right-1], out[c.right], out[c.right+1], out[c.right+2]) != (1, x, y, 0):
        raise AssertionError("conditional write")
    # The runner applies an edit after the sample at its tick.
    if flip in ("x", "y"):
        j = c.edits()[flip][1]-out.start
        out = Row(out.data[:j]+str(1-int(out.data[j]))+out.data[j+1:], out.start)
        x ^= flip == "x"
        y ^= flip == "y"
    before = observe(gate, c.right-ORIGIN+3, 11)
    after = observe(out, c.right-ORIGIN+3, 1)
    if before != (4*c.u+1+c.x, 4*c.d+1) or after != (4*c.u+1+x, 4*c.d+1-y):
        raise AssertionError(("meter", before, after))
    q = int(after[0] == after[1])
    sent = obs[a+11, c.left-17, c.right-c.left+22]
    if int(sent[:18][::-1], 2) != 0x202c1+c.k or "1" in sent[18:-5]:
        raise AssertionError("second receiver")
    if int(sent[-5]) != (1 ^ (x | y)):
        raise AssertionError("NOR")
    if any(obs[t, ORIGIN-1, 3] != "000" for t in range(a+11, b-1)):
        raise AssertionError("early second contact")
    if obs[b-1, ORIGIN-1, 3] != f"10{q}":
        raise AssertionError("second comparison")
    if obs[b, ORIGIN-17, 18][-1] != str(1-q):
        raise AssertionError("second control")
    write = c.k ^ (1-q), q
    if obs[b+10, ORIGIN-7, 4] != f"1{write[0]}{write[1]}0":
        raise AssertionError("second write")
    return used, Trace(r, before, after, q, write)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("delay", "gap", "u", "d"):
        parser.add_argument(key, type=int)
    parser.add_argument("--x", default=1, type=int)
    parser.add_argument("--k", default=1, type=int)
    parser.add_argument("--flip", choices=("b", "control", "x", "y"))
    args = parser.parse_args()
    try:
        data = Input(args.delay, args.gap, args.u, args.d, args.x, args.k)
        engine, log = replay(data, flip=args.flip)
    except ValueError as exc:
        parser.error(str(exc))
    print(engine, "diagnostic" if args.flip else "ordinary")
    if args.flip:
        t, j = data.edits()[args.flip]
        print(f"edit at tick {t}, site {j}")
    print(f"tick 0       A={data.counts.a} B={data.counts.b}")
    print(f"tick 512     A={data.counts.a} B={data.counts.b+1}")
    print(f"tick {data.first_time:<7} U={log.old[0]} V={log.old[1]} choose={'UV'[log.address]}")
    print(f"tick {data.first_time+10:<7} U={log.new[0]} V={log.new[1]}")
    print(f"tick {data.second_time:<7} equal={log.equal}")
    print(f"tick {data.second_time+10:<7} result={log.write[0]}{log.write[1]}")
