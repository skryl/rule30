"""A stationary two-counter transfer with a reloading physical Y adder."""
import argparse
from typing import NamedTuple

from research.double_relay.joint.double_relay_joint import Observation, _natural, line
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row

SHARD = 0x6606C34737B
ALARM = "110001"


class Report(NamedTuple):
    first: int
    steps: tuple


def seed(x, y):
    if not _natural(x) or not _natural(y):
        raise ValueError("expected two natural counters")
    base = line(1, y)
    return Row(base.data+"0"*(1024*x)+f"{SHARD:048b}"[::-1], base.start-512*x)


def inspect(row, limit):
    """Decode one boundary using bounded physical searches, without a clock."""
    d = next(i for i in range(limit+1) if row[20+i])
    origin = 2 if d == 2 else -d
    n = next(i for i in range(limit, -1, -1) if row[origin-i])//1024
    a, b = row[origin-1], row[origin-2]
    if row[origin+4]:
        pc = "test"
    else:
        pc = "halt" if row[origin+20] else "addY"
        a ^= 1
        b ^= a
    return pc, d//512, n+(a+2*b-n) % 4


def location(x, i, name):
    if not _natural(i) or i > x or name not in ("test", "low", "high"):
        raise ValueError("choose a live test or either of its writes")
    t = 512*i
    if name == "test":
        return t, 20+t-512*x
    if i == x:
        raise ValueError("the last test has no increment")
    return t+34, t+34-512*x-(1 if name == "low" else 2)


def preview(x, y, i, *, flip=False, backend="auto"):
    """Read the PC and the raw +34 pair after a literal X-zero intervention."""
    row = seed(x, y)
    t, at = location(x, i, "test")
    windows = [(t+2, at+2, 1), (t+34, at+12, 2)]
    _, (pc, raw) = sample(row, windows, backend=backend, flip=(t, at) if flip else None)
    return int(pc), int(raw, 2)


def transfer(x, y, *, edit=None, backend="auto"):
    row = seed(x, y)
    if edit is not None and edit[1] not in ("low", "high"):
        raise ValueError("only low and high writes restart the full countdown")
    flip = location(x, *edit) if edit is not None else None
    limit = 1024*(x+4*(y//4))+7
    ticks = [512*i+t for i in range(x+1) for t in (0, 2)]
    windows = [(t, -2*limit, 3*limit+21) for t in ticks]
    _, data = sample(row, windows, backend=backend, flip=flip)
    steps = tuple(Observation(t, *inspect(Row(s, -2*limit), limit)) for t, s in zip(ticks, data))
    _, hit = first(row, ALARM, ticks[-1], site=17, backend=backend, flip=flip)
    if hit != ticks[-1]:
        raise AssertionError("station did not first fire on the halt transition")
    return Report(hit, steps)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--edit", choices=("low", "high"))
    parser.add_argument("--cycle", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        report = transfer(args.x, args.y, edit=(args.cycle, args.edit) if args.edit else None,
                          backend=args.backend)
        for obs in report.steps:
            print(*obs)
        print("First alarm", report.first)
    except ValueError as exc:
        parser.error(str(exc))
