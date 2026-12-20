"""Apply a four-bit truth table to a physical six-cell Rule 30 register."""

from argparse import ArgumentParser

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_saturate import BEAT, HEAD
from research.general.grid_revisit.grid_revisit_visit import side
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

# In scan order, each 0 expands to 14 cells and each 1 to 20 cells.
WORDS = (
    "0000011000011111011101101", "0000111011010111111001000",
    "0000101101010001111101110", "0000011111100011001001111",
    "0000011111000100011111011", "0010000101111110110101001",
    "1010111000001001111101010", "0000011000011111011110101",
    "1110000101001101100110110", "0010010100001111111100110",
    "0010000011111101011010011", "0000101111111100001010110",
    "1010111000010101010011110", "0000011111111101010001100",
    "0000101100011010101111101", "0010000110101010011111101",
)


def install(i: int, a: int, opcode: int, *, invert=False) -> Row:
    """Change only site -6 to switch to the other target at a fixed address."""
    if min(i, a) < 0 or not 0 <= opcode < 16:
        raise ValueError("expected two nonnegative counts and opcode 0 through 15")
    west = f"{side(0, 0, a) ^ (32 if invert else 0):06b}"
    program = field(WORDS[opcode])[::-1]
    east = BEAT[::-1]*i + f"{HEAD[1]:016b}"
    return Row(west+program+east, -len(west))


def observe(row: Row, start: int, *, backend="auto", flip=None):
    """Sample before and after, returning the target first in both strings."""
    times = (start, start+324)
    return sample(row, ((t, t-6, 6) for t in times), backend, flip=flip)


def execute(i: int, a: int, opcode: int, *, invert=False, backend="auto"):
    return observe(install(i, a, opcode, invert=invert), 12*i, backend=backend)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("east", type=int)
    parser.add_argument("west", type=int)
    parser.add_argument("opcode", type=lambda s: int(s, 0))
    parser.add_argument("--invert", action="store_true", help="flip the initial target cell")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, words = execute(args.east, args.west, args.opcode, invert=args.invert, backend=args.backend)
    print(name, "target | five address cells")
    for shift, word in zip((0, 324), words):
        t = 12*args.east+shift
        print(f"tick {t}, site {t-6}   {word[0]} | {word[1:]}")


if __name__ == "__main__":
    main()
