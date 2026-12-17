"""A five-one controller, literal work tape and a pair of conditional writes."""

from argparse import ArgumentParser

from research.forward_loom.weave.forward_loom_weave import step
from research.general.grid_delay import grid_receiver as r
from research.general.grid_delay import grid_running as g
from research.general.grid_delay import grid_serial as s


CLOCK = (2, 0, -1, -3, -4, -12, -13, -16, -20)
HIGH = (-20, -18, -16, -15, -14, -12, -1)
CARRY = (-21, -19, -15, -12, -10, -9, 1)


def install(word, width):
    """The first input letter is at -30, the next at -31, and so on."""
    if set(word) - {"0", "1"} or width < 29 + len(word) or width < 34:
        raise ValueError("use a binary word and a window covering the whole tape")
    return g.five(width) | sum(int(b) << (width - 30 - j) for j, b in enumerate(word))


def clock(x, width):
    return "".join(map(str, g.physical(x, width, CLOCK)))


def positive(x, width, sites):
    return all(g.physical(x, width, sites))


def read(x, width):
    return g.physical(x, width, (-30, -31, -32, -33))


def first(p, q, z, w):
    return 1 - p, q ^ (1 - p), z ^ p, w ^ z ^ (1 - (p | q))


def second(p, q, z, w):
    return 1 - p, q ^ p, z ^ (1 - p), w ^ z ^ p


def cycle(p, q, z, w):
    return 1 - p, q, z ^ (1 - p), w ^ z ^ (q & (1 - p))


def rounds(word, width, ticks):
    """Recognize rounds from current samples alone."""
    x = install(word, width)
    for t in range(ticks):
        if s.ready(x, width, -30):
            yield t, x
        x = step(x)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="0000")
    args = parser.parse_args()
    size = max(48, len(args.word) + 29)
    print("tick   pqzw  +512  +1024  change at -34")
    for at, y in rounds(args.word, size, 32769):
        states = [r.evolve(y, d) for d in (0, 512, 1024, 1025)]
        cells = ["".join(map(str, read(v, size))) for v in states[:3]]
        changed = r.coordinate(states[2] ^ states[3], size, -34)
        print(f"{at:5d} ", cells[0], "", cells[1], "", cells[2], " ", changed)
