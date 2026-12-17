"""Retain two growing amounts during a physical equality test and write."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.balances.watch_head_balances import _read
from research.watch_head.cascade.watch_head_cascade import _wind


def word(x, y, q):
    return 0x211+2*x+4*y+8*q


def pair(a, b, q=0):
    """An arbitrary pair on blank backgrounds, without a receiver."""
    if min(a, b) < 0 or q not in (0, 1):
        raise ValueError("use nonnegative amounts and a binary address")
    l, r = -22-16*b, 6+16*a
    high = word(a % 2, b % 2, q)
    return Row("1"+"0"*(r-l-10)+f"{high:010b}"[::-1], l)


def decode(row):
    """Uses only the current finite row and the fixed coordinate system."""
    if row.left != "0" or row.right != "0" or "1" not in row.data:
        raise ValueError("expected nonempty finite support on blank backgrounds")
    l = row.start+row.data.index("1")
    r = row.start+row.data.rindex("1")
    x, y, q = (row[r-i] for i in (8, 7, 6))
    if (r+10) % 8 or (l+r) % 16 or r-l < 10:
        raise ValueError("misaligned endpoints")
    if any(row[r-9+i] != ((word(x, y, q) >> i) & 1) for i in range(10)):
        raise ValueError("incomplete upper port")
    return _read((r+10)*64, x), _read((-l-6)*64, y), q


@dataclass(frozen=True)
class Input:
    u: int
    d: int
    q: int = 0
    k: int = 1

    def __post_init__(self):
        if not 0 <= self.d <= self.u or self.q not in (0, 1) or self.k not in (0, 1):
            raise ValueError("use lengths 0 ≤ d ≤ u and bits q,k")

    @property
    def marker(self):
        return -22-2048*self.d

    @property
    def source(self):
        return 22+2048*self.u

    @property
    def finish(self):
        return 41+2048*self.d

    def edits(self):
        return {"control": (7, self.source+1), "x": (8, self.source), "y": (8, self.source+1)}


@lru_cache(maxsize=64)
def seed(c):
    width = c.source-c.marker+17
    high = word(1, 0, c.q)
    low = _wind(0x202c1+c.k, width, 9, high)
    return Row("1"+"0"*5+f"{(high << width) | low:0{width+10}b}"[::-1], c.marker-32)


@dataclass(frozen=True)
class Trace:
    before: tuple
    address: int
    changed: tuple
    signal: int
    equal: int
    write: tuple
    current: tuple | None


def replay(c, *, backend="auto", flip=None):
    """Check all intervening operations, including every NOR at the upper port."""
    if flip is not None and flip not in c.edits():
        raise ValueError("flip control, x or y")
    row = seed(c)
    r, l = c.source, c.marker-32
    tick = c.finish
    visits = range(0, tick, 8)
    full = [(t, l-t, r-l+1+2*t) for t in (0, 8, tick-1)]
    windows = full+[(7, r-2, 10), (9, c.marker-17, r-c.marker+18)]
    windows += [(t, -1, 3) for t in range(9, tick-10)]
    windows += [(tick-10, -17, 18), (tick, -7, 4)]
    for t in visits:
        windows += [(t, l-t-1, 2), (t, r+t-9, 11), (t+1, r+t-8, 1)]
    windows.sort()
    used, raw = sample(row, windows, backend, flip=c.edits().get(flip))
    seen = dict(zip(windows, raw))
    v0, v8, last = (Row(seen[w], w[1]) for w in full)
    before = decode(v0)
    if before != (128*c.u+1, 128*c.d+2, c.q):
        raise AssertionError("initial amounts")
    if int(seen[7, r-2, 10][::-1], 2) != 0x3e1+8*c.q:
        raise AssertionError("late address")
    # Single-site diagnostic substitutions take effect after that tick's sample.
    if flip in ("x", "y"):
        j = c.edits()[flip][1]-v8.start
        v8 = Row(v8.data[:j]+str(1-int(v8.data[j]))+v8.data[j+1:], v8.start)
    changed = decode(v8)
    p = c.q ^ (flip == "control")
    if changed != (before[0]+1-p, before[1]+p, 1-p) and flip not in ("x", "y"):
        raise AssertionError("increment")
    x, y, q = 1, 0, c.q
    a, b = before[:2]
    for t in visits:
        if seen[t, l-t-1, 2] != "01":
            raise AssertionError(("left edge", t))
        port = int(seen[t, r+t-9, 11][::-1], 2)
        if port != word(x, y, q):
            raise AssertionError(("upper port", t, port))
        if t == 8:
            x ^= flip == "x"
            y ^= flip == "y"
        if int(seen[t+1, r+t-8, 1]) != 1 ^ (x | y):
            raise AssertionError(("NOR", t+1))
        if flip not in ("x", "y"):
            u = _read((r+t+10)*64, x)
            v = _read((-l+t-6)*64, y)
            if (u, v) != (a, b):
                raise AssertionError(("amounts", t, u, v, a, b))
        if t == 0:
            q = p
        a, b = a+1-q, b+q
        x, y, q = x ^ (1-q), y ^ q, 1-q
    sent = seen[9, c.marker-17, r-c.marker+18]
    signal = int(sent[-1])
    if int(sent[:18][::-1], 2) != 0x202c1+c.k or "1" in sent[18:-1]:
        raise AssertionError("lower receiver disturbed")
    equal = int(changed[0] == changed[1])
    if any(seen[t, -1, 3] != "000" for t in range(9, tick-11)):
        raise AssertionError("premature detection")
    if seen[tick-11, -1, 3] != f"10{equal}" or int(seen[tick-10, -17, 18][-1]) == equal:
        raise AssertionError("comparison")
    out = c.k ^ (1-equal), equal
    if seen[tick, -7, 4] != f"1{out[0]}{out[1]}0":
        raise AssertionError("wrong write")
    # The two independent bit edits need not preserve the alternating schedule.
    current = None if flip in ("x", "y") else decode(last)
    if current is not None:
        added = 2+128*c.d
        if current != (changed[0]+added, changed[1]+added, changed[2]):
            raise AssertionError("balances at second write")
    return used, Trace(before, p, changed, signal, equal, out, current)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("u", "d"):
        parser.add_argument(key, type=int)
    parser.add_argument("--q", default=0, type=int)
    parser.add_argument("--k", default=1, type=int)
    parser.add_argument("--flip", choices=("control", "x", "y"))
    args = parser.parse_args()
    try:
        data = Input(args.u, args.d, args.q, args.k)
        engine, event = replay(data, flip=args.flip)
    except ValueError as exc:
        parser.error(str(exc))
    print(engine, "diagnostic" if args.flip else "ordinary")
    if args.flip:
        t, j = data.edits()[args.flip]
        print(f"edit at tick {t}, site {j}")
    print(f"tick 0       U,V={event.before[:2]}")
    print(f"tick 7       choose={'UV'[event.address]}")
    print(f"tick 8       U,V={event.changed[:2]}")
    print(f"tick 9       NOR={event.signal}")
    print(f"tick {data.finish-11:<7} equal={event.equal}")
    if event.current is not None:
        print(f"tick {data.finish-1:<7} U,V={event.current[:2]}")
    print(f"tick {data.finish:<7} result={event.write[0]}{event.write[1]}")
