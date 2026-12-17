"""Common release clock with only finitely many non-rotation gates per input.

Each cell can be computed without finding the last enabled gate. A radius
for the complete row is not supplied. patch() takes a known finite prefix
and constructs its continuation by rotation commands.
"""

from itertools import islice
from typing import NamedTuple

from research.two.barrington import two_barrington as barrington
from research.two_reach.first import two_reach_first as first
from research.double.live_paths.double_live_paths import read
from research.general.recurrent.recurrent import LEFT
from research.general.rule30.rule30 import Row
from research.two_feedback.serial.two_feedback_serial import clock


class Slot(NamedTuple):
    dimension: int
    label: int
    tests: tuple
    pins: tuple

    def enabled(self, labels, pc, x, y):
        """Only operand intervals and the entry take part here."""
        return labels == self.dimension+1 and pc == self.label and all(
            read((), x, y, a) for a in self.tests if a[0] in ("first", "second"))

    def issue(self, table, pc, x, y):
        if not self.enabled(len(table), pc, x, y):
            return (0,)*len(self.pins)
        return first.global_issue(self.pins, table, pc, x, y)


def slots(t):
    """Unvalued layout for the zero-based global release stage t."""
    if t < 0:
        raise ValueError("negative stage")
    n = 0
    while first.stride(n) <= t+1:
        index, residue = divmod(t+1, first.stride(n))
        if residue == 0:
            for q in range(n+1):
                entry = "atom", ("entry", n, q)
                for tests in first.batch(n+1, q, index-1):
                    lifted = first.term(("input", n, a) for a in tests)
                    u = tuple(barrington.script(("both", entry, lifted)))
                    yield Slot(n, q, tests, u+(1,)*(2*((2*len(u)) % 5)))
        n += 1


def stage(t, table, pc, x, y):
    if not 0 <= pc < len(table) or min(x, y) < 0:
        raise ValueError("invalid initial configuration")
    for gate in slots(t):
        yield from gate.issue(table, pc, x, y)
    yield from (0,)*5


def feed(table, pc, x, y):
    """Infinite row source. Every finite prefix takes finitely many steps."""
    t = 0
    while True:
        yield from stage(t, table, pc, x, y)
        t += 1


def cell(table, pc, x, y, i):
    """Exact physical cell of the full infinite-run input, including both tails."""
    n = max(0, (56-i)//57)
    return first.dense(islice(feed(table, pc, x, y), n))[i]


def patch(word):
    """Exact physical row for a finite command prefix followed by all lows.

    This is the complete infinite-run input only if the supplied command
    prefix already includes every high. No test for that is assumed.
    """
    word = tuple(word)
    r = 939+633*len(word)
    seam = 180+len(LEFT)*(r//len(LEFT)+1)
    n = (r+56)//57
    inner = first.dense(word+(0,)*(n-len(word))).data[-r-8:]
    return Row(clock(seam)[r:][::-1]+inner, -seam, LEFT)
