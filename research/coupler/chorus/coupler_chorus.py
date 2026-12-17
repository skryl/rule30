"""Finite checks of the Chorus geometry and rightmost-header timing."""

from typing import NamedTuple

from research.compass_queue.flare.compass_queue_flare import bit
from research.coupler.current.coupler_current import hear, hops
from research.general.orbits.orbits import sample
from research.queue_veto.fuseline.queue_veto_fuseline import first010
from research.general.rule30.rule30 import Row, binary


class Landing(NamedTuple):
    runner: str
    position: int
    arrival: int
    heard: bool


def cone(d, extra=0, east="", west="1", backend="auto"):
    """One translated restored cone. Its rightmost pin is at 13*extra."""
    if d < 200 or extra < 0:
        raise ValueError("expect d >= 200 and a nonnegative link count")
    m = hops(d)+extra
    width = d+80+39*extra
    pin = 13*extra
    cells = "".join(bit(66+i) for i in range(-width, 0))
    x = Row(cells+"0"+binary(east), pin-width, binary(west))
    position = pin-13*m
    runner, cells = sample(x, [(t, position, 1) for t in range(26*m+1)], backend)
    column = "".join(cells)
    when = first010(column)
    return Landing(runner, position, pin+when, hear(column))


def wake(data, d, t, backend="auto"):
    """Both initial highs at a trial's two stationary columns, from tick zero."""
    m = hops(d)
    w = binary(data)
    wait = len(w)+2+13*m
    if t < wait or d < 200:
        raise ValueError("need a later trial beyond the initial edge")
    edge = len(w)+1
    x = Row("1"+w+"1", 0, "".join(bit(66-i) for i in range(143)))
    sites = (t+edge, t-1-13*m)
    _, cells = sample(x, [(u, i, 1) for u in range(t+1) for i in sites], backend)
    return tuple(cells[i::2].index("1") for i in range(2))


def returns(stride, base, low, depth, count):
    """Small analogue of the divisibility recursion with supplied depths."""
    if stride <= 0 or min(base, low, count) < 0:
        raise ValueError("invalid trial")
    q = 0
    steps = []
    for i in range(count+1):
        exponent = depth(stride*q)
        if not 0 <= exponent <= 16384:
            raise ValueError("use a small analogue for numerical replay")
        steps.append((13*q, exponent))
        if i < count:
            q += 1 << exponent
    first = low+(-(base+13*q+low)) % (1 << steps[-1][1])
    return [(first+offset, k) for offset, k in steps]
