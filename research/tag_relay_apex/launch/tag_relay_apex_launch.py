"""Launch the sixteen moving register phases with an unrestricted east."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS, evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

KEY = 0x4da5266
EDGE = 0xccccdb00ce6
TICKS = 662
START = -645
TAPS = (8, 16, 110, 127)
VALUES = (4, 3, 9, 8, 12, 11, 5, 14, 13, 1, 6, 2, 0, 15, 10, 7)


def pulse(i):
    if i not in range(16):
        raise ValueError("expected a phase from 0 to 15")
    z = evolve((PHASES[i] << 27) | KEY, 22)
    return word(evolve(z << 1280, 640) % (1 << 400), 400)


@lru_cache(maxsize=16)
def load(target, backend="auto"):
    """Common western cells, in increasing site order, ending at −1."""
    z = preload(binary(target), 640, (0,), backend) + "0"*1280
    pairs = tuple((EDGE >> (2*t)) & 3 for t in range(22))
    return preload(z, 22, pairs, backend) + word(KEY, 27)


def seed(i, target="", left="0", right="0", backend="auto"):
    if i not in range(16):
        raise ValueError("expected a phase from 0 to 15")
    x = load(target, backend)
    return Row(x+word(PHASES[i], WIDTHS[i]), -len(x), left, right)


def replay(i, target="101101001100", left="0", right="0", backend="auto"):
    x = seed(i, target, left, right, backend)
    windows = [(t, t-27, 2) for t in range(22)]
    windows.append((TICKS, START-len(target), len(target)+400))
    _, data = sample(x, windows, backend)
    if "".join(data[:-1]) != word(EDGE, 44):
        raise AssertionError("western history")
    if data[-1] != target+pulse(i):
        raise AssertionError("launch")
    z = data[-1][-400:]
    value = sum(int(z[j]) << r for r, j in enumerate(TAPS))
    if value != VALUES[i] or (z[4] == "1") != (i == 14):
        raise AssertionError("phase")
    return value


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--right", default="0")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print("phase   four taps   site −641")
    for i in range(16):
        x = replay(i, right=args.right, backend=args.backend)
        print(f"{i:5d}   {word(x, 4)}        {pulse(i)[4]}")
