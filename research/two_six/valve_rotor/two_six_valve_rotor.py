"""An autonomous two-counter branch and restoring loop in the +1 frame.

The two tests reach their results after 6 and 7 physical ticks. The
detector reads a fixed seven- or eight-site window moving right at
unit speed. There are no writes, scheduled gates or adaptive waits.
"""

from argparse import ArgumentParser

from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State
from research.two_six.valve.two_six_valve import evolve


TABLE = (("decX", 1, 2), ("decY", 3, 4), ("decX", 0, 0),
         ("incX", 5), ("halt",), ("incY", 0))
# Each entry gives the position of the two unit bits and six one-hot PC bits.
SITES = {
    0: (8, 4, (0, 11, 11, 11, 11, 11)),
    6: (6, 1, (11, 8, 2, 11, 11, 11)),
    7: (5, 3, (8, 11, 11, 2, 0, 11)),
    8: (8, 4, (11, 11, 2, 11, 11, 8)),
}


def head(x, y):
    return 1711+256*int(x > 0)+16*int(y > 0)


def block(a, b):
    return 97350+a+32*b


def period(width):
    """Certified common return time. The actual least period may be shorter."""
    return 64*4**((17*(width+2)+2)//3)


def compile_row(x, y, width=None):
    if min(x, y) < 0:
        raise ValueError("negative counter")
    if width is None:
        width = max(1, max(x, y).bit_length())
    if width < 0 or max(x, y) >= 1 << width:
        raise ValueError("payload field too short")
    a, b = max(0, x-1), max(0, y-1)
    value = (head(x, y) << 17) | block(0, 0)
    for i in range(width):
        value = (value << 17) | block((a >> i) & 1, (b >> i) & 1)
    value = (value << 17) | 10
    return Row(bin(value)[2:][::-1], -17*(width+2))


def frame(row, t):
    """Exact moving suffix. Lower sites outside the supplied patch are discarded."""
    if t < 0 or row.right != "0":
        raise ValueError("expected a nonnegative date and blank right tail")
    data = evolve(int(row.data[::-1], 2), t)
    return Row(format(data, f"0{len(row.data)}b")[::-1], row.start)


def read(row, t):
    """Use the first marker disagreement. No supplied width or old state."""
    x, y, pc = SITES[t]
    labels = [q for q, j in enumerate(pc) if row[j]]
    if len(labels) != 1:
        raise ValueError("missing or multiple labels")
    a, b = 0, 0
    i = 0
    while True:
        j = -17*(i+2)
        if j < row.start:
            raise ValueError("missing terminator")
        if row[j+1] != row[j+2]:
            break
        a += row[j] << i
        b += row[j+5] << i
        i += 1
    return State(labels[0], row[x]+a, row[y]+b), i


def alarm(value, short=False):
    """Packed head, bit zero at the western end."""
    return (value >> 1) & 127 == 96 if short else value & 255 == 193


def pulses(value, ticks=64, short=False):
    times = []
    for t in range(ticks):
        if alarm(value, short):
            times.append(t)
        value = evolve(value, 1)
    return times


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=3)
    parser.add_argument("y", type=int, nargs="?", default=2)
    args = parser.parse_args()
    row = compile_row(args.x, args.y)
    print("patch length", len(row.data), "start", row.start)
    for t in SITES:
        state, width = read(frame(row, t), t)
        print("tick", t, state)
        if state.pc == 4:
            break
    else:
        print("certified lap", period(width))
    v = head(args.x, args.y)
    print("first 128 moving alarm ticks", pulses(v, 128))


if __name__ == "__main__":
    main()
