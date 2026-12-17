"""Stationary false positives inside the common Track.Fixed header region.

The proof of the reduction to 36 initial bits is in TrackQuorumHeader.lean.
All sites and times supplied here are physical Queue coordinates.
"""

import argparse
from dataclasses import dataclass, field

from research.compass_queue.overview.compass_queue import body


SPAN = 84442495429115915
REFERENCE = 1 | ((body("001000000000") // 2) << 1)


@dataclass
class First:
    """First completion dates, keyed by the pattern as an integer.

    Spatial bit zero is the western cell. Temporal bit zero is the latest
    reading. A temporal word may only start at or after the cutoff.
    """

    across: dict[int, int] = field(default_factory=dict)
    down: dict[int, int] = field(default_factory=dict)


def region(site, width, steps):
    """Applicability of Header.fixed for every requested observation."""
    return (width > 0 and steps > 0 and
            site - (steps - 1) >= -4 * SPAN - 1 and
            site + width - 1 + steps - 1 + 2 <= SPAN)


def rows(first, width, steps):
    """The exact reference run. The t-th answer uses update t+1."""
    if not region(first, width, steps):
        raise ValueError("rectangle outside the common reference region")
    mask = (1 << width) - 1
    x = REFERENCE
    for t in range(steps):
        x = (x << 2) ^ ((x << 1) | x)
        j = first + t + 2
        if j <= -width or j >= x.bit_length():
            yield 0
        else:
            yield ((x >> j) if j >= 0 else x << -j) & mask


def scan(sites=(0,), width=10, steps=11385, cutoff=0):
    """Check spatial and temporal words for nearby stationary receivers."""
    found = {s: First() for s in sites}
    if not found or width <= 0 or not 0 <= cutoff < steps:
        raise ValueError("supply sites, positive width and a cutoff before the end")
    lo = min(found)
    cols = list(found.values())
    offsets = [s - lo for s in found]
    mask = (1 << width) - 1
    hist = [0] * len(cols)
    for t, row in enumerate(rows(lo, max(offsets) + width, steps)):
        if t < cutoff:
            continue
        for i, offset in enumerate(offsets):
            a = (row >> offset) & mask
            hist[i] = ((hist[i] << 1) | (a & 1)) & mask
            cols[i].across.setdefault(a, t)
            if t + 1 - cutoff >= width:
                cols[i].down.setdefault(hist[i], t)
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sites", nargs="+", type=int, default=[0])
    parser.add_argument("--width", type=int, default=10)
    parser.add_argument("--steps", type=int, default=11385)
    parser.add_argument("--cutoff", type=int, default=0)
    a = parser.parse_args()
    result = scan(a.sites, a.width, a.steps, a.cutoff)
    print("site direction distinct possible last-first-tick")
    for site, record in result.items():
        for name, seen in (("across", record.across), ("down", record.down)):
            print(site, name, len(seen), 1 << a.width, max(seen.values(), default="-"))


if __name__ == "__main__":
    main()
