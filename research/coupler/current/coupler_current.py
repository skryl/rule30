"""Replay the finite crossing cones on a translated Flare plate."""

from typing import NamedTuple

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.queue_veto.fuseline.queue_veto_fuseline import first010
from research.general.rule30.rule30 import Row, binary


def hops(d):
    k = (d+41)//39
    return k+int((39*k-d)%11 == 2)


def hear(column, arm=0):
    for t in range(arm+11, len(column)):
        if column[t] != column[t-11]:
            return column[t-6] == column[t-1] == "0" and column[t:t+3] == "010"
    return False


class Crossing(NamedTuple):
    runner: str
    column: str
    change: int
    first: int | None


def crossing(d, fault=False, east="", west="", backend="auto"):
    """Test a restored pin at zero against an eastbound veto at −d."""
    if d < 200:
        raise ValueError("expected at least 200 sites")
    k = hops(d)
    start = -d if fault else -d-80
    data = [bit(66+i) for i in range(start, 0)]
    if fault:
        data[0] = str(1-int(data[0]))
    row = Row("".join(data)+"0"+binary(east), start, binary(west) or "0")
    runner, out = sample(row, [(t, -13*k, 1) for t in range(26*k+1)], backend)
    column = "".join(out)
    change = next(t for t in range(11, len(column)) if column[t] != column[t-11])
    return Crossing(runner, column, change, first010(column))
