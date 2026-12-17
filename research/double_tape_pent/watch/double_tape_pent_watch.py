"""Rearm a five-state all-tick detector without resetting the station.

Each instruction consists of three 6566-tick passes. The finite cone below
ends at the last requested opening. Lean proves the full infinite trace.
"""
from functools import lru_cache
from itertools import chain

from research.double_tape_pent.overview.double_tape_pent import Loop, install, literal, table, tape
from research.general.orbits.orbits import cone
from research.general.packets.relay import packed

TURN = (1, 2, 3, 4, 0)
BACK = (4, 0, 1, 2, 3)
ID = tuple(range(5))
SWAP = (0, 2, 1, 3, 4)
WIDTH = 6568
PERIOD = 19698
PIN = 13665


def _sample(enable):
    if enable not in (False, True):
        raise ValueError("expected a Boolean report flag")
    return table(TURN if enable else ID), BACK if enable else ID


def command(enable, destinations):
    """Test for zero when enabled and perform any five-state operation."""
    sample, back = _sample(enable)
    f = tuple(destinations)
    if len(f) != 5 or any(q not in ID for q in f):
        raise ValueError("expected five destinations between 0 and 4")
    last = SWAP if f[back[0]] == 1 else ID
    return sample, table(tuple(last[f[i]] for i in back)), table(last)


def ask(enable, bit):
    """The fixed pin reads bit 13665 ticks after this instruction starts."""
    sample, back = _sample(enable)
    return sample, table(back), Loop(literal(bit).commands + (140453,) * 5)


@lru_cache(maxsize=4)
def detector(backend="auto"):
    return table(TURN).load(backend=backend) + "01"


def build(program, state, backend="auto"):
    """Return a finite row and the inclusive last valid observation date."""
    program = tuple(tuple(op) for op in program)
    if not program:
        raise ValueError("provide at least one opening")
    if any(len(op) != 3 or any(p.period != PERIOD // 3 for p in op) for op in program):
        raise ValueError("expected three ten-command passes per instruction")
    through = PERIOD * (len(program) - 1)
    # Only the first pass at the last opening is in the detector cone.
    lower = tape(tuple(chain.from_iterable(program))[:-2], backend)
    return install(lower, state), through


def hits(program, state, *, backend="auto", flip=None):
    """Scan every ordinary tick. An optional (tick, site) edit precedes that read."""
    row, through = build(program, state, backend)
    if flip is not None:
        t, j = flip
        if not 0 <= t <= through or not -WIDTH-through+t <= j < through-t:
            raise ValueError("edit outside the detector cone")
    target = packed(detector(backend))
    mask = (1 << WIDTH)-1
    data = packed(cone(row, -WIDTH-through, through))
    found = []
    for t in range(through+1):
        if flip is not None and t == flip[0]:
            data ^= 1 << (flip[1]+WIDTH+through-t)
        if data >> (through-t) & mask == target:
            found.append(t)
        data ^= data >> 1 | data >> 2
    return found


if __name__ == "__main__":
    code = [ask(True, 0), command(True, ID), command(True, ID)]
    print("original", hits(code, 0))
    print("changed", hits(code, 0, flip=(PIN, -249)))
