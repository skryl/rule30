"""How much of the eastern half-row can influence an open counter test?"""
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


class Scope(NamedTuple):
    pickups: str
    ordinary: int
    adaptive: int
    paired: int
    retained: tuple


def retreat(checkpoint, site, steps, paired=False):
    """Recover the preceding right edge within one complete cone."""
    assert 0 <= site and site+2*steps < len(checkpoint)
    state = int(checkpoint[site:site+2*steps+1][::-1], 2)
    history = []
    for _ in range(steps):
        history.append(state)
        state = (state << 1) ^ (state | (state >> 1))
    shift = steps
    remaining = steps
    while remaining:
        if paired and remaining >= 2 and site+shift > steps and (
                history[remaining-2] >> (shift-2)) & 7 == 2:
            # At this 010, both steps preserve the prefix through the last bit.
            # Its last bit may vary on the intermediate tick.
            remaining -= 2
            continue
        for _ in range(min(remaining, 2)):
            remaining -= 1
            shift += 1-((history[remaining] >> shift) & 1)
    return site+shift-steps


def reach(row, site, t, *, backend="auto", stride=4096, extra=()):
    """Find a sufficient eastern bound by following the actual gate levels.

    Save periodic checkpoints on one orbit. Each reverse step only needs
    a small cone around the current edge, which is recomputed in memory.
    Extra observations supply independent readouts of that same orbit.
    """
    if t < 0 or stride < 1:
        raise ValueError("expected a nonnegative horizon and a positive stride")
    stride += stride % 2
    start = (t-1) % stride + 1
    times = [0, *range(start, t, stride)] if t else []
    checks = [(u, site-(start if u == 0 else stride), t-u+(start if u == 0 else stride)+1)
              for u in times]
    if not checks and not extra:
        return site, site, []
    windows = sorted([*checks, *extra])
    _, data = sample(row, windows, backend)
    raw = dict(zip(windows, data, strict=True))
    offset = narrow = 0
    for point in reversed(checks):
        length = site-point[1]
        offset = retreat(raw[point], offset, length)
        narrow = retreat(raw[point], narrow, length, paired=True)
    assert 0 <= narrow <= offset <= t
    return site+offset, site+narrow, [raw[p] for p in extra]


def replay(bit, sites, *, turns=3, stride=4096, backend="auto"):
    """Keep only sites within the computed bound, replay and compare."""
    if bit not in (0, 1) or turns < 1:
        raise ValueError("expected a bit and a positive number of turns")
    sites = tuple(sorted(set(sites)))
    left = capture(supply(turns, backend, DOWN), backend)
    east = tail(sites)
    row = Row(left+word(bit, 0)+east, 208-len(left))
    t = (turns-1)*PERIOD
    points = [(j*PERIOD, 220, 1) for j in range(turns)]
    bound, narrow, values = reach(row, 220, t, backend=backend, stride=stride, extra=points)
    keep = tuple(i for i in sites if i <= narrow)
    if keep != sites:
        reduced = Row(left+word(bit, 0)+tail(keep), 208-len(left))
        _, again, readings = reach(reduced, 220, t, backend=backend, stride=stride, extra=points)
        assert (again, readings) == (narrow, values)
    return Scope("".join(values), 220+t, bound, narrow, keep)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bit", type=int, choices=(0, 1))
    parser.add_argument("sites", type=int, nargs="*", help="initial high sites east of 220")
    parser.add_argument("--turns", type=int, default=3)
    parser.add_argument("--stride", type=int, default=4096)
    args = parser.parse_args()
    print(replay(args.bit, args.sites, turns=args.turns, stride=args.stride))
