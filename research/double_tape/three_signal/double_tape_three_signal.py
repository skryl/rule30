"""A stationary all-tick detector wrapping trit keys and arithmetic."""

from dataclasses import dataclass
from functools import lru_cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.three.double_tape_three import PERIOD, install
from research.double_tape.three_cycle.double_tape_three_cycle import Debit, tape
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row


def _duration(p):
    if isinstance(p, Debit):
        return p.period
    if p in (0, 1, 2):
        return PERIOD
    raise ValueError("expected a trit key or debit")


def minimum(program):
    """Smallest guard parameter certified by the uniform spacing bound."""
    return max(((807+_duration(p)+1211)//1212 for p in program), default=0)


def marker(m):
    _natural(m)
    return (1,)+(0,)*(3*m)


def wrap(program, m):
    """One identity word per instruction followed by a final marker."""
    program = tuple(program)
    guard = marker(m)
    if m < minimum(program):
        raise ValueError("guard too short for instruction durations")
    return tuple(k for p in program for k in guard+(1, p)) + guard


@lru_cache(maxsize=4)
def detector(m, backend="auto"):
    """Read this word at sites -len(word) through -1."""
    return tape(marker(m), backend)+"01"


@dataclass(frozen=True)
class Patch:
    row: Row
    ticks: tuple[int, ...]
    m: int

    def hits(self, backend="auto"):
        """Test the full contiguous word on every tick including endpoints."""
        word = detector(self.m, backend)
        target = int(word[::-1], 2)
        mask = (1 << len(word))-1
        through = self.ticks[-1]
        data = int(cone(self.row, -len(word)-through, through)[::-1], 2)
        out = []
        for t in range(through+1):
            if data >> (through-t) & mask == target:
                out.append(t)
            data ^= data >> 1 | data >> 2
        return out


def patch(program, state=0, m=None, *, left="0", right="0", backend="auto"):
    """Program-dependent tape, independent of state and arithmetic outcomes."""
    program = tuple(program)
    if m is None:
        m = minimum(program)
    lower = tape(wrap(program, m), backend)
    ticks = [0]
    for p in program:
        ticks.append(ticks[-1]+PERIOD*(3*m+2)+_duration(p))
    return Patch(install(lower, state, left, right), tuple(ticks), m)
