"""Compile a recurrent Rule 30 control tape with one packed inverse scan.

A slot begins with a 19-bit opcode followed by passes-1 clock commands.
All opcodes must satisfy the 13-tick shielding condition for use with
arbitrary right-hand data. The four string opcodes have this property.
"""
from functools import lru_cache

from research.compass.four_signed.compass_four_signed import inverse
from research.general.recurrent.recurrent import _evolve
from research.general.recurrent_program.recurrent_program import CLOCK, CODE


def _opcode(q):
    if isinstance(q, str) and q in CODE:
        return CODE[q]
    if not isinstance(q, int) or not 0 <= q < 1 << 19:
        raise ValueError("expected a 19-bit command or a two-bit opcode")
    return q


@lru_cache(maxsize=24)
def _fast(qs, d, passes, backend):
    if not isinstance(d, int) or not isinstance(passes, int) or d < 0 or passes < 1:
        raise ValueError("expected nonnegative padding and positive slot length")
    turns = passes*len(qs)+d
    if not turns:
        return ""
    # Evolve a temporary blank right side. The high end after each
    # 13-tick command is already determined when the next 19 bits arrive.
    high = 0
    for q in qs:
        high = _evolve((high << 19) | q, 13)
        for _ in range(passes-1):
            high = _evolve((high << 19) | CLOCK, 13)
    for _ in range(d):
        high = _evolve((high << 19) | CLOCK, 13)

    # At the end the remaining 53*turns cells are an alternating stripe
    # whose last cell is 1. Physical coordinates increase along this word.
    stripe = ("1" if turns % 2 else "") + "01" * (53*turns//2)
    target = stripe + f"{high:0{19*turns}b}"[::-1]
    return inverse(13*turns, target, backend)


def fast(qs, d, passes=40, backend="auto"):
    """Return the 72-cell-per-turn left patch, ordered west to east.

    Each slot can be given by '00', '01', '10', '11' or a packed integer.
    d is the number of final clock commands. Odd totals are supported.
    The returned patch excludes the independent packet on the right.
    """
    return _fast(tuple(map(_opcode, qs)), d, passes, backend)


def compact(qs, d, passes=40, backend="auto"):
    """Return the tape if its detector's 64 negative sites stay clear.

    All suffix checks concern the same absolute sites. Their time windows
    are contained in the first one. An insufficient right margin or a
    match of the negative part anywhere in that window returns None.
    """
    qs = tuple(qs)
    tape = fast(qs, d, passes, backend)
    if not qs:
        return tape
    elapsed = 13*passes*len(qs)
    center = 6*(passes*len(qs)+d)
    if center < elapsed:
        return None
    z = int(tape[::-1], 2) >> (len(tape)-center-64-elapsed)
    mask = (1 << 64)-1
    for j in range(elapsed, -1, -1):
        if (z >> j) & mask == 0xAAAAAAAAAAAAAAAA:
            return None
        z ^= (z >> 1) | (z >> 2)
    return tape
