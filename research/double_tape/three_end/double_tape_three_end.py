"""Finite stationary trit programs with one fixed exterior and permanent shutdown."""
from argparse import ArgumentParser
from typing import Sequence

from research.compass.overview.compass import stock
from research.double_tape.three.double_tape_three import CODE, EDGE, INITIAL, LEAD, PERIOD, undo
from research.double_tape.three_sync.double_tape_three_sync import CYCLE, hits, opcode
from research.general.rule30.rule30 import Row

STRIDE = 4141
WEST = "".join(str(stock(-77-i)) for i in range(101))


def load(keys: Sequence[int], backend="auto") -> str:
    """Splice a finite number of inverse steps into the common period-101 tail."""
    # Key 1 follows the supplied keys and is the last physical command.
    if any(k not in (0, 1, 2) for k in keys):
        raise ValueError("expected trit keys")
    tape = "".join(str(stock(i)) for i in range(-76, -28)) + f"{CODE[1]:026b}"[::-1]
    padding = WEST[::-1] * ((STRIDE-PERIOD)//101)
    for k in reversed(keys):
        tape = undo(PERIOD, padding + tape, EDGE, backend) + LEAD + f"{CODE[k]:026b}"[::-1]
    return tape


def lower(program: Sequence[Sequence[int]], backend="auto") -> str:
    return load([k for f in program for k in opcode(f)] + [0], backend)


def mount(data: str, q: int) -> Row:
    if q not in (0, 1, 2):
        raise ValueError("expected a trit")
    return Row(data + f"{INITIAL[q]:024b}"[::-1], -2-len(data), WEST, "0")


def install(program: Sequence[Sequence[int]], q: int, backend="auto") -> Row:
    return mount(lower(program, backend), q)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, choices=range(3))
    parser.add_argument("maps", nargs="*", help="three digits per map, e.g. 120 210")
    args = parser.parse_args()
    program = [tuple(int(c) for c in w) for w in args.maps]
    row = install(program, args.q)
    end = CYCLE*(len(program)+1)
    print(f"{len(row.data)} cells from site {row.start}, checked through tick {end}")
    for z in range(3):
        print(z, hits(row, z, end))
