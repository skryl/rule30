"""Divide live Restart traffic into pairs and update two physical cells.

Ray j lies at absolute site t - cut - j. All samples are fixed by k
before any of the three operands is chosen. No interventions are used.
"""

from argparse import ArgumentParser
from copy import copy
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal import controller

PLATE = (0x16A052D680A6C5873503117, 0x16AD73C4E8CF33873503117)
CLOCK = "212002122121212"
MARK = ("2012201220", "220201220")
PAIR = ("121222021212121202001212020202", "202001212020202121222021212121")
TAIL = (("1221200212", "121222021212121212200212"),
        ("2002122120", "202001212020202120122120"))


@dataclass(frozen=True)
class Layout:
    pairs: int
    cut: int
    delay: int
    bits: tuple[str, ...]

    @property
    def date(self) -> int:
        return self.delay+60+30*self.pairs

    def row(self, a: int, b: int, c: int) -> Row:
        """One literal at -2 and a two-site operand code at the west end."""
        if any(x not in (0, 1) for x in (a, b, c)):
            raise ValueError("expected three bits")
        word = self.bits[b+2*c]+f"{int(a)}00"
        return Row(word, 1-len(word), "0", "0")


@lru_cache(maxsize=8)
def layout(pairs: int) -> Layout:
    if pairs <= 0:
        raise ValueError("expected a positive number of pairs")
    prep = controller("1?+"+"1"*(2*pairs-1))
    cut, delay = prep.width+3, prep.depth
    prep.append(PLATE[0], 89, CLOCK[::-1]*4)
    inputs = []
    for bc in range(4):
        p = copy(prep)
        p.append(bc, 2, "")
        inputs.append(f"{p.word:0{p.width}b}")
    return Layout(pairs, cut, delay, tuple(inputs))


@dataclass(frozen=True)
class Report:
    engine: str
    states: tuple[int, ...]
    full: str
    divided: str
    operands: str
    control: str
    written: str


def _trit(word: str) -> str:
    return "2" if word[0] == "1" else word[1]


def replay(board: Layout, a: int, b: int, c: int, backend="auto") -> Report:
    """Trace the 89 control rays and both interfaces in ordinary Rule 30.

    The common horizon includes the longer of the two marker words.
    All returned strings are chronological except the two-bit readouts,
    which list rays in increasing order.
    """
    queries = [(t, t-board.cut-90, 91)
               for t in range(board.delay, board.date+24)]
    engine, raw = sample(board.row(a, b, c), queries, backend)
    r = board.date-board.delay
    return Report(engine,
                  tuple(int(raw[t][2:], 2) for t in range(0, r-30, 15)),
                  "".join(_trit(s[2:4]) for s in raw),
                  "".join(_trit(s[1:3]) for s in raw[60:]),
                  raw[r][:2][::-1], raw[r+1][2:4][::-1], raw[r+3][:2][::-1])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", type=int, default=2)
    args = parser.parse_args()
    q = layout(args.pairs)
    print(f"{q.cut+91} sites, cut {q.cut}, starts {q.delay}, result at {q.date+3}")
    print("a b c    operands   control   written   first 9 trits after pairs")
    for a, b, c in product(range(2), repeat=3):
        h = replay(q, a, b, c)
        print(f"{a} {b} {c}       {h.operands}         {h.control}        "
              f"{h.written}          {h.divided[-24:-15]}     {h.engine}")


if __name__ == "__main__":
    main()
