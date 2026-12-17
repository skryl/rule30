"""Two literal bits control a recurring Rule 30 register across 6,331 cells."""
import argparse
from dataclasses import dataclass
from pathlib import Path
import re

from research.general.recurrent.recurrent import DOCK, LEFT, _evolve
from research.general.rule30.rule30 import Row


MODE, DATA, SIZE = 15227, 21558, 21600
LOAD, PERIOD = 2336, 16  # units of 13 ticks
MASK = (1 << SIZE) - 1


def _patterns():
    # The three constants in the Lean proof are the only shared data.
    file = Path(__file__).resolve().parents[3] / "Rule30" / "RecurrentRangeData.lean"
    return tuple(int(h, 16) for h in re.findall(r"0x[0-9a-f]{5000,}", file.read_text()))


HIGH, FIRST, SECOND = _patterns()


def pattern(a, b):
    return HIGH if a else FIRST if b else SECOND


def start(a, b):
    """Exactly two changes to a fixed template, no time shift."""
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits")
    x = FIRST ^ (a << MODE) ^ ((1-b) << DATA)
    return Row(DOCK + f"{x:0{SIZE}b}"[::-1], -len(DOCK), LEFT)


@dataclass(frozen=True)
class Visit:
    tick: int
    origin: int
    word: int

    @property
    def bits(self):
        return tuple((self.word >> i) & 1 for i in (MODE, DATA))


def replay(row, visits, edit=None, address=DATA, load=LOAD):
    """One ordinary light cone with an optional diagnostic edit.

    The record at the chosen visit is sampled before the flip. Include
    every initial cell needed through the final observation. The high
    edge of the integer can never influence a reported bit from outside
    the cone. Nothing is reloaded at any intermediate time.
    """
    if visits <= 0 or load < 0 or (edit is not None and not 0 <= edit < visits):
        raise ValueError("expected a positive count, nonnegative load and valid edit")
    if address not in (MODE, DATA):
        raise ValueError("expected one of the two register sites")
    last = load + PERIOD*(visits-1)
    lo, hi = -19*last, SIZE-1 + 7*last
    x = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    for k in range(visits):
        n = load + PERIOD*k
        x = _evolve(x, 13*(PERIOD if k else load))
        offset = -19*n-lo
        yield Visit(13*n, -6*n, (x >> offset) & MASK)
        if k == edit:
            x ^= 1 << (offset+address)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="literal mode and data bits")
    parser.add_argument("--visits", type=int, default=6)
    parser.add_argument("--edit", type=int, help="flip the data just after this observation")
    parser.add_argument("--mode", action="store_true", help="edit the mode instead")
    args = parser.parse_args()
    if len(args.bits) != 2 or set(args.bits) - {"0", "1"}:
        parser.error("expected two bits")
    row = start(*map(int, args.bits))
    print("tick    mode site   data site   mode data")
    for v in replay(row, args.visits, args.edit, MODE if args.mode else DATA):
        print(f"{v.tick:5d} {v.origin+MODE:12d} {v.origin+DATA:11d}", *v.bits, sep="    ")
