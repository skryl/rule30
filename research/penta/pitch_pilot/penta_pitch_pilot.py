"""Two 13-bit markers of a separate, unmodified Rule 30 orbit."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.penta.cord.penta_cord import dwell
from research.general.rule30.rule30 import Row


ADMIT = 2557
SAMPLE = 2676


def seed():
    """Blank east, periodic west, 873-cell patch occupying sites -38 through 834."""
    head, tail = dwell()
    return Row(head[::-1], 835-len(head), tail)


class Trace(NamedTuple):
    raw: list
    admitted: list
    sampled: list


def replay(count, through=None, row=None):
    """Run the full cone, testing every pin at every tick.

    A per-pin latch disables both outputs permanently on the first
    sample marker. Entries are (tick, site) pairs, plus the detected
    word for the raw list. The time index never controls a test.
    """
    if count < 1:
        raise ValueError("need at least one pin")
    if through is None:
        through = 39*(count-1)+8
    if through < 0:
        raise ValueError("negative time")
    if row is None:
        row = seed()
    pins = [-18*j-1 for j in range(count)]
    lo, hi = pins[-1]-6-through, pins[0]+6+through
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    raw, admitted, sampled = [], [], []
    spent = set()
    for t in range(through+1):
        for i in pins:
            w = (z >> (i-6-lo-t)) & 8191
            if w not in (ADMIT, SAMPLE):
                continue
            raw.append((t, i, w))
            if i in spent:
                continue
            if w == ADMIT:
                admitted.append((t, i))
            else:
                sampled.append((t, i))
                spent.add(i)
        z ^= (z >> 1) | (z >> 2)
    return Trace(raw, admitted, sampled)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int, nargs="?", default=12)
    parser.add_argument("--through", type=int)
    args = parser.parse_args()
    data = replay(args.count, args.through)
    print("input markers", data.admitted)
    print("output markers", data.sampled)
    print("later matches suppressed", len(data.raw)-len(data.admitted)-len(data.sampled))
