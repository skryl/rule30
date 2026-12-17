"""A third, live quotient countdown on the two-counter Rule 30 board."""
import argparse
from typing import NamedTuple

from research.double_relay.drift.double_relay_drift import inspect as drift_read
from research.double_relay.joint.double_relay_joint import Observation, _natural
from research.double_relay.split.double_relay_split import seed as split_seed
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row

SITE = 9
ALARM = "1101"


class Result(NamedTuple):
    first: int
    live: tuple
    flip: tuple | None


def lane(capacity):
    return 70+1024*capacity


def seed(x, y, *, capacity=None):
    """Return the linear patch with X and Y encoded twice each."""
    k = x if capacity is None else capacity
    if not _natural(k) or not _natural(x) or not _natural(y) or k < x:
        raise ValueError("need natural inputs and a capacity at least X")
    base = split_seed(x, y)
    start = -65-512*x-2048*y
    data = "01"*((base.start-start)//2)+base.data
    data += "0"*(lane(k)+512*y-start-len(data))+"1"
    i = -64-512*x-start
    return Row(data[:i]+str(1-int(data[i]))+data[i+1:], start, "10", "0")


def inspect(row, capacity, limit):
    """Read all active instructions on one row using fixed layout bounds."""
    if not _natural(capacity) or not _natural(limit) or not limit:
        raise ValueError("need a natural capacity and positive search limit")

    def distance(a):
        for i in range(limit+1):
            if row[a+i]:
                return i
        raise ValueError("missing east marker")

    def branch(x, y):
        return ("second", x-1, y) if x else ("last", 0, y)

    d = next((j for j in range(36, 37+limit) if row[-j] != 1-j % 2), None)
    if d is None:
        raise ValueError("missing west mark")
    if d == 36:
        a, b = distance(19), distance(lane(capacity)-1)
        if a % 512 == 1:
            return "first", a//512, b//512
        return branch(a//512, b//512)
    if d % 256 == 48:
        return "drain", 0, (d-48+256)//512
    if d % 256 == 63:
        return branch((d-63)//512, 0)
    if d % 256 not in (62, 64):
        raise ValueError("not an active instruction")
    pc, x, _ = drift_read(row, limit)
    if pc == "first":
        return pc, x, 0
    if pc == "bump":
        return pc, x, (d-62+256)//512-x-1
    return pc, x, (d-64+256)//512-x


def location(x, y, q, s):
    if not all(map(_natural, (x, y, q, s))) or q == 0 or q+s >= x-y:
        raise ValueError("need a positive transfer phase and a strictly shorter live X")
    return 512*y+256*q, 20+256*q+512*s


def replay(x, y, *, capacity=None, edit=None, backend="auto"):
    """Replay all live instructions. An optional (q,s) moves X minus s into Y."""
    k = x if capacity is None else capacity
    row = seed(x, y, capacity=k)
    flip = None if edit is None else location(x, y, *edit)
    limit = max(64+512*x, 512*y+1)
    times = [512*i+p for i in range(min(x, y)+1) for p in (0, 1)]
    if x > y:
        span = x-y if edit is None else sum(edit)
        for q in range(span+1):
            t = 512*y+256*q
            if q:
                times.append(t)
            if not q % 2 and q < span:
                times.append(t+2)
        p = span+2*(x-y-span)
        t = 512*y+256*span+16
        times += [t+256*min(2*i, p) for i in range((p+1)//2+1)]
    left = -36-limit
    right = lane(k)+limit
    windows = [(t, left, right-left+1) for t in times]
    _, rows = sample(row, windows, backend=backend, flip=flip)
    live = []
    for t, word in zip(times, rows):
        if flip and t == flip[0]:
            # The light-cone driver samples before applying the flip.
            i = flip[1]-left
            if word[i] != "0":
                raise AssertionError("nonblank insertion site")
            word = word[:i]+"1"+word[i+1:]
        live.append(Observation(t, *inspect(Row(word, left), k, limit)))
    expected = 512*x+(11 if x < y else 73)
    _, hit = first(row, ALARM, expected, backend=backend, site=SITE, flip=flip)
    if hit != expected:
        raise AssertionError("missed first stationary report")
    return Result(hit, tuple(live), flip)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--capacity", type=int)
    parser.add_argument("--edit", type=int, nargs=2, metavar=("PHASE", "SHORTER_X"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        result = replay(**vars(args))
        for value in result.live:
            print(*value)
        print("First report", result.first, "edit", result.flip)
    except ValueError as exc:
        parser.error(str(exc))
