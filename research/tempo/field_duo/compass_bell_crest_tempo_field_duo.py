"""Two Queue contacts, the generated controls, and the site-2 oscillator."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_focus.compass_queue_flare_focus import LEFT, _inverse
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


WORD = "01111011111"
MISS = 33754
FIRST = (111, 16804)
SECOND = (151, 16799)
HIGH = 16835
LOW = 16830


@lru_cache(maxsize=1)
def lower():
    """The entire western word is constant across the experiment."""
    j = 16799
    a = j-17
    wall = "".join(bit(37+i-a) for i in range(9, a))
    y = int((wall+f"{9937:016b}"[::-1])[::-1], 2)
    width = j-1-9
    for _ in range(20):
        for pair in (1, 2)*4:
            width -= 1
            y = _inverse(y >> 1, width, pair)
        y |= 282 << width
        width += 9
    if width != 16818-9:
        raise AssertionError("wrong stock length")
    return f"{y:0{width}b}"[::-1]+f"{2466:012b}"[::-1]


def encode(a, b, n):
    """Encode the tape ab followed by n zeros."""
    if a not in (0, 1) or b not in (0, 1) or n < 0:
        raise ValueError("need two bits and a nonnegative tail length")
    data = lower()+f"{10+32*a+b:09b}"[::-1]+"10"*(60+n)+"1"
    return Row(data, 9, LEFT)


def controls(row, a, b, e, f, *, raw=False, backend="auto"):
    """Sample each contact before any edit of that contact."""
    d = 2 if a else 6
    changes = ([(d, LOW+d)] if raw else [])
    if e:
        changes.append(FIRST)
    if f:
        changes.append(SECOND)
    windows = [(0, LOW, 7), (1, 16839, 3), (4, HIGH+4, 2),
               (32, LOW+32, 7)]
    _, (base, table, high, low) = sample(row, windows, backend)
    if (base[0], base[5], table) != (str(b), str(a), "101"):
        raise AssertionError(("bad raw inputs", base, table))
    if (int(high[::-1], 2) ^ int(base[5:][::-1], 2),
            int(low[::-1], 2) ^ int(base[::-1], 2)) != (1, 1):
        raise AssertionError("wrong Queue tap")
    windows = [(d, LOW+d, 1), (*FIRST, 1), (112, 16805, 1),
               (*SECOND, 1), (152, 16800, 1), (160, 16782, 18)]
    mode, obs = sample(row, windows, backend, flips=changes)
    later = (a | b) if e else (b ^ raw)
    hit = ((1-b) if f else ((1-a) | b)) if e else (a | (b ^ raw ^ f))
    expected = [b, 1-a, a ^ e, 1-later, later ^ f, 9937+(hit << 17)]
    actual = [int(v[::-1], 2) for v in obs]
    if actual != expected:
        raise AssertionError((changes, actual, expected))
    return mode, changes, hit


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    changes: tuple
    missing: int | None
    alarm: int | None


def replay(a, b, n=0, *, e=False, f=False, raw=False, backend="auto"):
    if raw and (e or f):
        raise ValueError("raw and pulse diagnostics are separate")
    row = encode(a, b, n)
    _, changes, hit = controls(row, a, b, e, f, raw=raw, backend=backend)
    windows = [(i, -2, 5) for i in range(MISS+23)]
    mode, samples = sample(row, windows, backend, flips=changes)
    y = "".join(v[-1] for v in samples)
    t = next((i for i in range(11, len(y)) if y[i] != y[i-11]), None)
    if y[:11] != WORD or t != (MISS if hit else None):
        raise AssertionError(("wrong clock", changes, y[:11], t))
    if t is not None and y[t] != "0":
        raise AssertionError("clock first changed to high")
    m = next((i for i, v in enumerate(samples) if v[:4] == "0011"), None)
    if m != (MISS+1 if hit else None):
        raise AssertionError(("wrong spatial alarm", changes, m))
    return Result(mode, len(row.data), tuple(changes), t, m)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--n", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    for e, f, raw in [(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1)]:
        print(replay(args.a, args.b, args.n, e=e, f=f, raw=raw, backend=args.backend))
        if not args.diagnostic:
            break
