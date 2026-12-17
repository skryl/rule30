"""Read a three-site full adder and subsequent two-bit updates on a raw Rule 30 orbit."""

from argparse import ArgumentParser
from itertools import product
import re

from research.drum.mirror_stream.drum_mirror_stream import strip
from research.drum.pitch_logic.drum_pitch_logic import ENTRY, NAND, check, script
from research.drum.pitch_logic_intake.drum_pitch_logic_intake import CHOOSE, PAIR, ROOT, STOCK
from research.drum.pitch_logic_intake_triple.drum_pitch_logic_intake_triple import EDGE
from research.general.rule30.rule30 import Row


def _route():
    text = (ROOT / "DrumPitchLogicIntakeAdderTable.lean").read_text()
    raw = text.split("def route : List Nat := [")[1].split("]")[0]
    words = tuple(map(int, re.findall(r"\d+", raw)))
    if len(words) != 594:
        raise ValueError("unexpected adder route length")
    return words


ROUTE = _route()
PREFIX = PAIR + CHOOSE.commands() + ROUTE
WIDTH = 20+7*len(PREFIX)
STOP = len(PREFIX)//3


def select(f, g):
    """Bit n in each four-bit table gives that output on population count n."""
    if any(not isinstance(i, int) or i not in range(16) for i in (f, g)):
        raise ValueError("expected two four-bit tables")
    return tuple(2*((f >> n) & 1)+((g >> n) & 1) for n in range(4))


def install(size, program, u, right="0"):
    """The three digits of u are at +15, +54 and +92, most significant first."""
    if not isinstance(u, int) or u not in range(8):
        raise ValueError("expected three bits")
    west = strip(PREFIX + script(size, program))
    a, c, d = u >> 2, (u >> 1) & 1, u & 1
    packet = STOCK ^ (a << 22) ^ (c << 61) ^ ((1-d) << 99)
    return Row(west + f"{packet:0{WIDTH}b}"[::-1], -7-len(west), "0", right)


def replay(size, program, u, backend="auto", right="0"):
    """Check the two early receipts, every quiet tap, full adder and later updates."""
    program = tuple(tuple(f) for f in program)
    row = install(size, program, u, right)
    a, c, d = u >> 2, (u >> 1) & 1, u & 1
    before = [((0, 15, 1), str(a)), ((0, 54, 1), str(c)), ((0, 92, 1), str(d)),
              ((13, 9, 1), str(a)), ((485, -214, 1), "0"), ((4697, -2158, 1), str(a)),
              ((6786, EDGE[2*a+c]-3139, 1), str((a | (1-c)) ^ d))]
    before.extend(((13*i, -26-6*i, 19), f"{q:019b}"[::-1]) for i, q in enumerate(PREFIX))
    for k, label in ((12, 2*a), (66, a), (120, 2*c+a), (174, a ^ c)):
        before.append(((39*k, -7-18*k, 20), f"{ENTRY[label]:020b}"[::-1]))
    for k in range(STOP):
        front = {12: a, 120: c}.get(k, 0)
        before.append(((17+39*k, -1-18*k, 1), str(front)))
        if k % 6 in (2, 3):
            # With rear zero the active data lamp is in group six.
            # With rear one it is in group three. Every report is low.
            lit = (a and k == 12+2+36) or (c and k == 120+2+(18 if a else 36))
            before.append(((25+39*k, -1-18*k, 1), str(int(lit))))
    return check(row, size, program, a+c+d, backend, start=(17+39*STOP, -18*STOP), upstream=before)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--all", action="store_true", help="all pairs of symmetric functions")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"), default="auto")
    args = parser.parse_args()
    if args.all:
        runs = 0
        for f, g, u in product(range(16), range(16), range(8)):
            name, _ = replay(2, (select(f, g),), u, args.backend)
            runs += 1
        print(name, runs, "runs passed")
    else:
        for u in range(8):
            name, (n, out) = replay(2, (NAND,), u, args.backend)
            print(name, f"{u:03b}", "carry and sum", f"{n:02b}", "NAND write", f"{out:02b}")
