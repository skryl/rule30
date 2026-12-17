"""An active-low westward relay, read continuously at one cell."""

from typing import NamedTuple

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_drift.compass_queue_flare_drift import LEFT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def first010(column):
    start = column.find("010")
    return None if start < 0 else start+2


def relay(tail, hops=2, backend="auto"):
    """A low at zero, bare to its west and free on its east."""
    if hops < 1:
        raise ValueError("positive hop count required")
    row = Row("0"+binary(tail), 0, "".join(bit(65-i) for i in range(143)))
    windows = [(t, -13*j, 1) for t in range(26*hops+1)
               for j in range(1, hops+1)]
    _, cells = sample(row, windows, backend)
    return tuple(first010("".join(cells[i::hops])) for i in range(hops))


def seed(n, u, v, early, tail=""):
    if not (0 < u < v and n >= 0):
        raise ValueError("expected 0 < u < v and n >= 0")
    data = [bit(635+i) for i in range(858*(n+v)+27)]
    data[858*(n+u)] = "0" if early else "1"
    data[858*(n+v)] = "0"
    return Row("".join(data)+binary(tail), 597, LEFT, "0")


class Reading(NamedTuple):
    runner: str
    current: int
    site600: int | None
    site587: int | None


def observe(n, u, v, early, tail="", backend="auto", *, flip=False):
    """Read two columns from tick zero. Optional flip is a diagnostic."""
    if n < 1:
        raise ValueError("positive current date required")
    row = seed(n, u, v, early, tail)
    time, site = 1716*n, 600+858*u
    windows = [(t, j, 1) for t in range(1716*(n+v)+27) for j in (600, 587)]
    windows.insert(2*time, (time, site, 1))
    runner, cells = sample(row, windows, backend, flip=(time, site) if flip else None)
    current = int(cells.pop(2*time))
    return Reading(runner, current, first010("".join(cells[::2])),
                   first010("".join(cells[1::2])))
