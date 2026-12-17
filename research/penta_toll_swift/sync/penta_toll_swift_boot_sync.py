"""Check the open receiver's stationary clock at every tick of a finite test."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.penta_toll_swift.overview.penta_toll_swift import PERIOD
from research.penta_toll_swift.bounce.penta_toll_swift_boot_down import DOWN
from research.penta_toll_swift.loop.penta_toll_swift_boot_fifo import tail
from research.penta_toll_swift.loop.penta_toll_swift_boot_loop import capture
from research.penta_toll_swift.solo.penta_toll_swift_boot_solo import supply
from research.penta_toll_swift.ring.penta_toll_swift_ring import word
from research.general.rule30.rule30 import Row


# Relative offsets from a candidate turn, all at site -5590.
HIGHS = (31, 604, 1174, 1744, 2311, 2881, 3451, 4021, 4591, 5162, 5731, 6307,
         6872, 7441, 8011, 8583, 9153, 9723, 10295, 10863, 11432, 12001, 12572,
         13141, 13711, 14286, 14851, 15421, 15991, 16562, 17132)
PROBES = ((11516, 0),) + tuple((11906+j, int(b)) for j, b in enumerate("00010111")) + tuple(
    (11579+j, 1) for j in HIGHS)


class Report(NamedTuple):
    through: int
    pickups: str
    starts: tuple
    zeros: tuple
    pairs: tuple


def alignments(column):
    """Bit t is high exactly when the forty offsets from t all match."""
    n = len(column)-max(d for d, _ in PROBES)
    if n < 1:
        raise ValueError("expected a full clock window")
    mask = (1 << n)-1
    stream = int(column[::-1], 2)
    for delta, level in PROBES:
        window = stream >> delta
        mask &= window if level else ~window
    return mask


def replay(bit, sites, *, turns=3, backend="auto"):
    """Check every clock phase and the 34,527-bit plate at every clock hit."""
    if bit not in (0, 1) or turns < 1:
        raise ValueError("expected one bit and a positive number of turns")
    east = tail(sites)
    # The last probe window reaches into the next western period.
    left = capture(supply(turns+1, backend, DOWN), backend)
    row = Row(left+word(bit, 0)+east, 208-len(left))
    plate = left[-34514:] + word(0, 0)
    assert len(plate) == 34527
    starts = tuple(j*PERIOD for j in range(turns))
    end = turns*PERIOD-1
    stop = end+max(d for d, _ in PROBES)
    points = [(t, -5590, 1) for t in range(stop+1)]
    points.extend((t, -34306, len(plate)) for t in starts)
    points.extend((t+348, 3, 1) for t in starts)
    points.sort()
    assert row.start <= min(i-t for t, i, _ in points)
    _, data = sample(row, points, backend)
    column = "".join(v for (_, i, _), v in zip(points, data, strict=True) if i == -5590)
    assert alignments(column) == sum(1 << t for t in starts)
    images = [v for (_, i, _), v in zip(points, data) if i == -34306]
    contacts = [v for (_, i, _), v in zip(points, data) if i == 3]
    pickups = "".join(snapshot[-1] for snapshot in images)
    zeros = tuple(t for t, snapshot in zip(starts, images, strict=True) if snapshot == plate)
    assert zeros == tuple(t for t, b in zip(starts, contacts, strict=True) if b == "1")
    assert zeros == tuple(t for j, t in enumerate(starts) if ("0"+pickups)[j:j+2] == "00")
    pairs = tuple(t for t in zeros if t+PERIOD in zeros)
    return Report(end, pickups, starts, zeros, pairs)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bit", type=int, choices=(0, 1))
    parser.add_argument("sites", type=int, nargs="*", help="high sites initially east of 220")
    parser.add_argument("--turns", type=int, default=3)
    args = parser.parse_args()
    print(replay(args.bit, args.sites, turns=args.turns))
