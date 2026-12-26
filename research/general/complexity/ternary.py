"""Add three independent compact binary words with a physical ternary carry.

The inputs run least significant digit first. The 19 Prime fields are
fixed. The constructor never computes a carry or a sum. Each sampled
carry comes from three ordinary cells of one unmodified orbit.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache
from itertools import product
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from . import merge
from .succinct import Copies, Join, Lit, Word, bit, encode

BLOCK = 173282
STEP = 122544
SHIFT = BLOCK - STEP
HEADER = merge.finger.START
PINS = ((11835, 19185, 126793, 136379),
        (28605, 38191, 47777, 145965), (66949, 76535, 86121))
SOURCES = {p: i for i, group in enumerate(PINS) for p in group}
# Indices are a, b, d. Each first and second reread uses that same input.
# An underscore here denotes an explicit constant, either zero or one.
FIELDS = (("L", "_0"), ("L", 0), ("L", 0),
          ("X", 1), ("X", 1), ("X", 1),
          ("X", "_1"), ("X", 2), ("X", 2), ("X", 2),
          ("X", "_0"), ("H", "_1"), ("X", "_0"), ("X", 0), ("X", 0),
          ("X", 1), ("L", "_0"), ("X", "_0"), ("L", "_0"))


@cache
def record(symbol):
    """Raw cells for a triple in order of increasing ray number."""
    return "".join(merge.field(letter, symbol[index] if isinstance(index, int)
                               else int(index[-1])) for letter, index in FIELDS)


class Visit(NamedTuple):
    incoming: int
    low: int
    outgoing: int


def windows(rounds):
    """Include the carry after the last requested addition."""
    for j in range(rounds+1):
        for k in range(3):
            yield 12+k+STEP*j, -23+k-SHIFT*j, 1
        if j < rounds:
            yield 63061+STEP*j, -26126-SHIFT*j, 1


def carry(bits):
    try:
        return {"100": 0, "001": 1, "010": 2}["".join(bits)]
    except KeyError as exc:
        raise ArithmeticError(("invalid carry marker", bits)) from exc


@dataclass(frozen=True)
class Stream:
    tables: tuple[Word, Word, Word]

    def __post_init__(self):
        if len(self.tables) != 3:
            raise ValueError("expected three compact words")

    def code(self):
        return "".join(map(encode, self.tables))

    def symbol(self, j):
        return tuple(bit(word, j) for word in self.tables)

    def at(self, site):
        """Read a single launch cell without expanding any word."""
        if site > 0:
            return 0
        if -site < len(HEADER):
            return int(HEADER[-site])
        j, i = divmod(-site-len(HEADER), BLOCK)
        if i in SOURCES:
            return bit(self.tables[SOURCES[i]], j)
        return int(record((0, 0, 0))[i])

    def row(self, limit=None):
        """Expand the finite patch. A limit keeps just its first records."""
        n = max(w.width for w in self.tables)
        if limit is not None:
            n = min(n, limit)
        data = HEADER + "".join(record(self.symbol(j)) for j in range(n))
        return Row(data[::-1], 1-len(data), record((0, 0, 0)))

    def replay(self, rounds, backend="auto"):
        if rounds <= 0:
            raise ValueError("expected a positive number of additions")
        # The last sampled ray is 35+BLOCK*rounds. Larger ray indices
        # cannot enter its past cone. In particular a long compact input
        # need not be expanded beyond the requested output prefix.
        name, raw = sample(self.row(rounds), windows(rounds), backend)
        visits = []
        for j in range(rounds):
            k = 4*j
            incoming = carry(raw[k:k+3])
            low = int(raw[k+3])
            outgoing = carry(raw[k+4:k+7])
            if (j == 0 and incoming) or low+2*outgoing != incoming+sum(self.symbol(j)):
                raise ArithmeticError(("wrong sum", j, incoming, low, outgoing))
            visits.append(Visit(incoming, low, outgoing))
        return name, visits


def delayed(x, y, z, n):
    """A product, n propagating records, then an independent z."""
    u = Join(Lit(str(x)), Join(Copies(n, Lit("0")), Lit(str(z))))
    v = Join(Lit(str(y)), Copies(n, Lit("1")))
    return Stream((u, v, Lit("")))


def cases(backend):
    """Generate carry 1 or 2 with preceding 111 records, never by injection."""
    for c in range(3):
        for digits in product(range(2), repeat=3):
            s = Stream(tuple(Lit("1"*c+str(d)) for d in digits))
            name, visits = s.replay(c+1, backend)
            if visits[-1].incoming != c:
                raise ArithmeticError("missing incoming carry")
            print(name, digits, visits[-1])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("avx512", "avx2", "auto", "python"),
                        default="auto")
    cases(parser.parse_args().backend)
