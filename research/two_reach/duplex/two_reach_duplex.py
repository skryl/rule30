"""One independent data wire alongside the five-state command stream."""

from research.general.recurrent.recurrent import _evolve
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two_reach.monitor.two_reach_monitor import BLOCK

TIMES = (39, 35, 29, 36, 39, 38, 30, 33, 37, 39, 26, 38, 35, 37, 38, 28)
TAPS = (8, 15, 23, 13, 9, 11, 22, 18, 11, 10, 28, 9, 13, 12, 10, 25)


def _bits(values):
    values = tuple(values)
    if any(v not in (0, 1) for v in values):
        raise ValueError("expected a bit stream")
    return values


def column(values, s=4, *, d=0):
    """Recover commands from site d at times 57*j+1+d.

    Also converts desired site readings into the commands producing them.
    """
    if d < 0 or s not in range(5):
        raise ValueError("invalid offset or state")
    z = PACKETS[s]
    result = []
    for j, observed in enumerate(_bits(values)):
        u = observed ^ (_evolve(z << 1, 18*j+1+d) & 1)
        result.append(u)
        z = _evolve((z << 57) | BLOCK[u], 39)
    return tuple(result)


def stream(data, program, *, switch=None):
    """Apply one program command per neutral block of ten data commands.

    Setting switch=k reverses the first command of data block k.
    """
    data, program = _bits(data), _bits(program)
    if (len(data) != len(program) or
            switch is not None and switch not in range(len(data))):
        raise ValueError("bad block count or switch index")
    return tuple(v for j, (u, b) in enumerate(zip(data, program))
                 for v in (u ^ (j == switch),)+(u,)*9+(b,))


def inverse(values, program, s=4, *, aligned=False):
    """Decode or prescribe the data stream with the separate program known.

    By default read site 0 every 627 ticks starting at tick 1. Set aligned
    to read +626 from the moving packet at each 429-tick block boundary.
    Prescribing output values can change infinitely many input bits.
    """
    values, program = _bits(values), _bits(program)
    if len(values) != len(program) or s not in range(5):
        raise ValueError("bad stream length or state")
    z = PACKETS[s]
    result = []
    for j, (v, b) in enumerate(zip(values, program)):
        lag = 429 if aligned else 198*j+1
        u = v ^ (_evolve(z << 1, lag) & 1)
        result.append(u)
        for command in (u,)*10+(b,):
            z = _evolve((z << 57) | BLOCK[command], 39)
    return tuple(result)


def gate(table):
    """Physical tick and offset from the starting packet of a data block."""
    if table not in range(16):
        raise ValueError("expected a four-entry truth table")
    t = TIMES[table]
    return t, t+TAPS[table]-57
