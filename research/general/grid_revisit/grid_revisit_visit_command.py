"""A physical four-bit truth table on the sum of two unbounded Rule 30 counts."""

from argparse import ArgumentParser

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_saturate import BEAT, HEAD
from research.general.grid_revisit.grid_revisit_visit import side
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

# The fixed instructions certified by GridRevisitVisitCommandPaths.lean.
WORDS = (
    "010011100100110", "011000000011111", "010011110101000", "011111100000010",
    "000010100111011", "011000110000111", "000011000111110", "010011101000110",
    "000010100110111", "011000111010001", "011000111100010", "011000111011000",
    "011000100011110", "111110001010000", "010011110110000", "010011101000101",
)


def install(i: int, a: int, opcode: int) -> Row:
    """Install three disjoint fields without evaluating the instruction."""
    if min(i, a) < 0 or not 0 <= opcode < 16:
        raise ValueError("expected two nonnegative counts and opcode 0 through 15")
    west = f"{side(0, 0, a+2):b}"
    program = field(WORDS[opcode])[::-1]
    east = BEAT[::-1]*i + f"{HEAD[1]:016b}"
    return Row(west+program+east, -len(west))


def listen(row: Row, through: int, *, backend="auto", flip=None):
    """Wait for three zeros on x=t. Sample six cells behind it 32 ticks later.

    Return the backend, last tick of the trigger, and raw result. The listener
    reads neither the input lengths nor the opcode. The finite replay budget
    can expire before either event.
    """
    if through < 0:
        raise ValueError("negative time limit")
    name, cells = sample(row, ((t, t-6, 7) for t in range(through+1)), backend, flip=flip)
    start = "".join(word[-1] for word in cells).find("000")
    if start < 0:
        return name, None, None
    end = start+2
    result = int(cells[end+32][0]) if end+32 <= through else None
    return name, end, result


def execute(i: int, a: int, opcode: int, *, backend="auto"):
    return listen(install(i, a, opcode), 197+12*i, backend=backend)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("east", type=int)
    parser.add_argument("west", type=int)
    parser.add_argument("opcode", type=lambda s: int(s, 0), help="e.g. 6 for XOR or 8 for AND")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, end, bit = execute(args.east, args.west, args.opcode, backend=args.backend)
    print(name, "first 000 ends at", end, "answer", bit, "tick", end+32, "site", end+26)


if __name__ == "__main__":
    main()
