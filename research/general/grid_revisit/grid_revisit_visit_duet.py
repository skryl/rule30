"""Run two conditional writes on the same six Rule 30 cells."""

from argparse import ArgumentParser

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_saturate import BEAT, HEAD
from research.general.grid_revisit.grid_revisit_visit import side
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

FIRST = (1, 10)
SECOND = (1, 3, 4, 6, 9, 11, 12, 13, 14, 15)

# Each pair has one fixed 696-site encoding in scan order.
WORDS = {
    (1, 1): "001000011111011111111100011000000100000000",
    (1, 3): "000000001111011111111101100000111000000000",
    (1, 4): "001001010001011111111001011000010100010000",
    (1, 6): "001001010001011111100011000111100001010000",
    (1, 9): "111111111011111111101110100100100100000",
    (1, 11): "001001010001010011110111110000110100010000",
    (1, 12): "000000001111011111111101010101000100000000",
    (1, 13): "001001010001011111100011101000101100010000",
    (1, 14): "001001010001011111100011000011110100100000",
    (1, 15): "001000011111101101010011111101000000000000",
    (10, 1): "000000100001011000011111001110010101101010",
    (10, 3): "000000100001011111111000011110101000001010",
    (10, 4): "000000001111011111111101010000000100110000",
    (10, 6): "000000001111011000110101010111000110001010",
    (10, 9): "001000011111011000111010001110000001001010",
    (10, 11): "000000000000011001111101110111100000111010",
    (10, 12): "111111111101010011101110001111001001010",
    (10, 13): "111111111011111111101000011000000111010",
    (10, 14): "111111111101101010110111110001001001010",
    (10, 15): "000011111101111110001111011011101101010",
}


def install(i: int, a: int, first: int, second: int) -> Row:
    if min(i, a) < 0 or (first, second) not in WORDS:
        raise ValueError("expected two nonnegative counts and a supported instruction pair")
    west = f"{side(0, 1, a):b}"
    program = field(WORDS[first, second])[::-1]
    east = BEAT[::-1]*i + f"{HEAD[1]:016b}"
    return Row(west+program+east, -len(west))


def listen(row: Row, through: int, *, backend="auto", flip=None):
    """Find 1?1?1 on x=t and read both results. No operand or code is supplied.

    The scan budget includes 'through'. Return None for any report still
    outstanding. In a diagnostic run flip is applied after sampling its tick.
    """
    if through < 0:
        raise ValueError("negative time limit")
    name, cells = sample(row, ((t, t-6, 7) for t in range(through+1)), backend, flip=flip)
    end = next((t for t in range(4, through+1)
                if cells[t-4][-1] == cells[t-2][-1] == cells[t][-1] == "1"), None)
    if end is None:
        return name, None, None, None
    one, two = (cells[end+k][:6] if end+k <= through else None for k in (10, 52))
    return name, end, one, two


def execute(i: int, a: int, first: int, second: int, *, backend="auto", trial=False):
    row = install(i, a, first, second)
    t = 12*i+468
    return listen(row, t+42, backend=backend, flip=(t, t-6) if trial else None)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("east", type=int)
    parser.add_argument("west", type=int)
    parser.add_argument("first", type=lambda s: int(s, 0), choices=FIRST)
    parser.add_argument("second", type=lambda s: int(s, 0), choices=SECOND)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--trial", action="store_true", help="invert the first result after reading it")
    args = parser.parse_args()
    name, end, one, two = execute(args.east, args.west, args.first, args.second,
                                  backend=args.backend, trial=args.trial)
    print(name, "first 1?1?1 ends at", end)
    for offset, word in ((10, one), (52, two)):
        t = end+offset
        print(f"tick {t}, site {t-6}   {word[0]} | {word[1:]}")
        if offset == 10 and args.trial:
            print("diagnostic flip at", t-6)


if __name__ == "__main__":
    main()
