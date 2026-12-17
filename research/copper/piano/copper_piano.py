"""Finite contact checks for the eight-phase timing construction.

These checks use exact integer ages and short CTS runs. The full fixed
interpreter and its Rule 30 space-time cones are only treated in Lean.
"""
from typing import NamedTuple

from research.copper.chant.copper_chant import age, latch
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode


class Setup(NamedTuple):
    command: int
    period: int
    tick: int
    links: int
    due: int


def layout(payload, tape, index):
    """Use only the input, requested rank index and fixed table."""
    if index < 0:
        raise ValueError("negative rank index")
    k = 8 * (len(tape) + 3 + index)
    half = (sum(map(len, latch(payload).program.rules)) + 1) // 2
    period = 1 << (half + half.bit_length())
    tick = period * ((517 << k) - age(0, tape))
    links = (period * (2098689 << k) - 73) // 129
    return Setup(k, period, tick, links, tick + 73 + 129 * links)


def check(payload, word, index):
    """Check the first synchronized authentic command, if any."""
    if not word:
        raise ValueError("nonempty latch input required")
    tape = encode(word)
    setup = layout(payload, tape, index)
    table = latch(payload).program
    for j, (phase, current) in enumerate(table.states(tape, setup.command + 1)):
        t = setup.period * (age(j, current) - age(0, tape))
        if setup.due <= t <= setup.due + 128:
            return j, phase, current
        if t > setup.due + 128:
            return None
    return None
