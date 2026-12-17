"""Check every possible 13-tick start in a stationary Bell110 trace."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_braid.bell110_dock.forward_loom_braid_bell110_dock import PERIOD, board, tape
from research.general.orbits.orbits import sample

SENSOR = -878
LOSS = 1331
WORD = "0111101010000"
START = LOSS-10


def column(laps, d, *, east="", right="0", flip=(), backend="auto"):
    if laps <= 0:
        raise ValueError("at least one full period is needed")
    changes = sorted(set(flip))
    if not set(changes).issubset(range(laps)):
        raise ValueError("each flip must name a lap")
    # Include the 12-tick overhang. Use the actual beginning of the following
    # control block even at the final crossing, rather than a blank boundary.
    n = -SENSOR-9+len(WORD)-1
    tail = tape(1, backend=backend)[-n:]
    row = board(laps, d, target=tail, east=east, right=right, backend=backend)
    probes = [(t, SENSOR, 1) for t in range(PERIOD*laps+len(WORD)-1)]
    name, raw = sample(row, probes, backend=backend, flips=[(PERIOD*k, -1) for k in changes])
    return name, "".join(raw)


def hits(trace):
    return tuple(t for t in range(len(trace)-len(WORD)+1) if trace.startswith(WORD, t))


@lru_cache(maxsize=3)
def reference(backend="auto"):
    _, raw = column(1, 1, backend=backend)
    if raw[LOSS] != "1" or raw[PERIOD:] != raw[:len(WORD)-1] or hits(raw):
        raise AssertionError("reference failed the cyclic absence test")
    return raw[:PERIOD]


@dataclass(frozen=True)
class Clock:
    backend: str
    starts_checked: int
    missing_highs: tuple[int, ...]
    marks: tuple[int, ...]


def replay(laps=1, d=0, *, east="", right="0", flip=(), backend="auto"):
    changes = set(flip)
    name, raw = column(laps, d, east=east, right=right, flip=changes, backend=backend)
    desired = []
    for k in range(laps):
        d = int(d) ^ int(k in changes)
        if d == 0:
            desired.append(k*PERIOD+LOSS)
    ref = reference(backend)
    diff = tuple(t for t, b in enumerate(raw) if b != ref[t % PERIOD])
    starts = hits(raw)
    if tuple(desired) != diff or starts != tuple(t-10 for t in desired):
        raise AssertionError((diff, starts, desired))
    return Clock(name, PERIOD*laps, diff, starts)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("laps", type=int, nargs="?", default=1)
    parser.add_argument("--bit", type=int, choices=(0, 1), default=0)
    parser.add_argument("--flip", type=int, action="append", default=[])
    args = parser.parse_args()
    print(replay(args.laps, args.bit, flip=args.flip))


if __name__ == "__main__":
    main()
