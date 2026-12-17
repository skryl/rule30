"""Two real tests, one stationary five-cell alarm, two unbounded counters.

The high bits occupy a logarithmic patch east of the controller. A
permanent alternating region subsequently pins the detector off.
"""

from argparse import ArgumentParser

from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State
from research.two_six.valve_rotor.two_six_valve_rotor import SITES, block, frame, head, period


PATTERN = (1, 0, 1, 1, 1)
START = 3
EDIT_TICK = 6
EXIT_SITE = 8
CUTOFF = 24


def compile_row(x, y):
    if min(x, y) < 0:
        raise ValueError("negative counter")
    w = max(1, max(x, y).bit_length())
    a, b = max(x-1, 0), max(y-1, 0)
    v = head(x, y)
    for i in range(w):
        v |= block((a >> i) & 1, (b >> i) & 1) << (32+17*i)
    v |= 10 << (32+17*w)
    return Row(format(v, f"0{32+17*(w+1)}b")[::-1], left="01")


def read(image, t):
    x, y, pc = SITES[t]
    labels = [q for q, j in enumerate(pc) if image[j]]
    if len(labels) != 1:
        raise ValueError("missing or multiple labels")
    a, b = 0, 0
    for i, j in enumerate(range(32, len(image.data), 17)):
        if image[j+1] != image[j+2]:
            return State(labels[0], a+image[x], b+image[y]), i
        a |= image[j] << i
        b |= image[j+5] << i
    raise ValueError("missing or damaged terminator")


def trial(row, edit=False, ticks=CUTOFF):
    """Physical cone. The sole optional intervention toggles the first zero exit."""
    lo, hi = START, START+len(PATTERN)-1
    cells = tuple(row[i] for i in range(lo-ticks, hi+ticks+1))
    for t in range(ticks+1):
        pad = ticks-t
        if edit and t == EDIT_TICK:
            j = EXIT_SITE-lo+pad
            if 0 <= j < len(cells):
                cells = cells[:j]+(1-cells[j],)+cells[j+1:]
        yield cells[pad:pad+len(PATTERN)]
        cells = tuple(a ^ (b | c) for a, b, c in zip(cells, cells[1:], cells[2:]))


def hits(row, edit=False):
    """The certified cutoff is sufficient on a legal encoding."""
    return [t for t, word in enumerate(trial(row, edit)) if word == PATTERN]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=3)
    parser.add_argument("y", type=int, nargs="?", default=0)
    args = parser.parse_args()
    row = compile_row(args.x, args.y)
    print("patch length", len(row.data))
    for t in SITES:
        state, width = read(frame(row, t), t)
        print("tick", t, state)
        if state.pc == 4:
            break
    else:
        print("certified lap", period(width+1))
    print("ordinary hit ticks", hits(row))
    print("hit ticks after flipping site 8 on tick 6", hits(row, edit=True))


if __name__ == "__main__":
    main()
