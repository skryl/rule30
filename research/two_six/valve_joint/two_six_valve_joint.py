"""Stationary four-cell alarm driven by two independently editable controls."""

from argparse import ArgumentParser

from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State
from research.two_six.valve.two_six_valve import evolve


PATTERN = (1, 1, 0, 1)
START = 5
CUTOFF = 37
# Physical offsets within one lap, one unit per register and six labels.
SITES = {
    0: (11, 13, (0, 27, 27, 27, 27, 27)),
    10: (22, 9, (27, 14, 8, 27, 27, 27)),
    11: (12, 14, (15, 27, 27, 9, 8, 27)),
    12: (23, 19, (27, 27, 13, 27, 27, 16)),
}


def block(x, y):
    return 176912+x+64*y


def compile_row(x, y):
    if min(x, y) < 0:
        raise ValueError("negative counter")
    width = max(1, max(x, y).bit_length())
    a, b = max(x-1, 0), max(y-1, 0)
    value = 16783+2048*int(x > 0)+8192*int(y > 0)
    for i in range(width):
        value |= block((a >> i) & 1, (b >> i) & 1) << (64+19*i)
    return Row(format(value, f"0{64+19*width}b")[::-1], left="01")


def frame(row, t):
    """Moving coordinates from -4 rightward, retaining four stripe cells."""
    if t < 0 or row.start != 0 or row.left != "01" or row.right != "0":
        raise ValueError("expected the fixed initial background")
    v = evolve((int(row.data[::-1], 2) << 4) | 5, t)
    return Row(format(v, f"0{len(row.data)+4}b")[::-1], start=-4)


def read(image, t):
    if image.right != "0":
        raise ValueError("expected a blank right tail")
    x, y, pc = SITES[t]
    labels = [q for q, site in enumerate(pc) if image[site-t]]
    if len(labels) != 1:
        raise ValueError("missing or multiple labels")
    a, b, i = 0, 0, 0
    while True:
        j = 64+19*i
        if not (image[j+9] or image[j+12]):
            return State(labels[0], a+image[x-t], b+image[y-t]), i
        a |= image[j] << i
        b |= image[j+6] << i
        i += 1


def trial(row, controls=None, ticks=CUTOFF):
    """Optionally replace only sites 8 and 9 at tick 10."""
    if controls is not None and (len(controls) != 2 or set(controls) - {0, 1}):
        raise ValueError("two independent bits are required")
    hi = START+len(PATTERN)-1
    cells = tuple(row[i] for i in range(START-ticks, hi+ticks+1))
    for t in range(ticks+1):
        pad = ticks-t
        if t == 10 and controls is not None:
            j = 8-START+pad
            cells = cells[:j]+tuple(controls)+cells[j+2:]
        yield cells[pad:pad+len(PATTERN)]
        cells = tuple(a ^ (b | c) for a, b, c in zip(cells, cells[1:], cells[2:]))


def hits(row, controls=None):
    return [t for t, word in enumerate(trial(row, controls)) if word == PATTERN]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=3)
    parser.add_argument("y", type=int, nargs="?", default=0)
    args = parser.parse_args()
    row = compile_row(args.x, args.y)
    print("patch length", len(row.data))
    for t in SITES:
        q, _ = read(frame(row, t), t)
        print("tick", t, q)
        if q.pc == 4:
            break
    print("ordinary", hits(row))
    for pair in ((0, 0), (0, 1), (1, 0), (1, 1)):
        print("controls", pair, "hit ticks", hits(row, pair))


if __name__ == "__main__":
    main()
