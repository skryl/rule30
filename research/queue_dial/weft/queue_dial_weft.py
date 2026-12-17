"""Bobbin Mark over a Lead receiver, with a diagnostic at each Surge crossing.

The command replay and calendar are exact. The separate raw Rule 30 replay
reduces the width-only delay, leaving the comparison and receiver unchanged.
"""
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.lace_mark.bobbin_lace_mark import advance, command, load, verify
from research.general.orbits.orbits import first, sample
from research.queue_dial.depth.queue_dial_depth import HEADER, age
from research.queue_dial.lead.queue_dial_lead import compile_row
from research.queue_dial.surge.queue_dial_surge import crossing, visits


@dataclass(frozen=True)
class Calendar:
    period: int
    unit: int
    delay: int
    pin: int
    launch: int
    due: int


def calendar(n):
    """Only the common input length is used."""
    if n < 0:
        raise ValueError("negative length")
    radius = (len(HEADER)+450*n+166+1)//2
    period = 1 << (radius.bit_length()+radius)
    unit = period << (1300*n+428)
    delay = 143*unit*((4 << (40*n+31))//143+2)
    k = 4*n+1+delay
    return Calendar(period, unit, delay, 80+286*k, delay+33*n+28, delay+33*n+149+572*k)


def verify_dates(x, y):
    """Check the calendar against literal Bobbin execution."""
    end = verify(x, y)
    j, tape = command(x, y)
    s = calendar(len(x))
    e = age(0, load(x, y))
    start = s.period*(age(j, tape)-e)
    following = s.period*(age(j+1, advance(j, tape, 1))-e)
    if not start < s.delay or not following > start:
        raise AssertionError("bad marker launch")
    if end is None:
        return None
    last = s.period*(age(end, "")-e)
    if not s.launch+4*s.unit+144 < following < last < s.due:
        raise AssertionError("bad crossing or exhaustion order")
    return end


@lru_cache(None)
def table():
    return tuple(visits())


def replay(x, y, residues=range(78), backend="auto"):
    """Probe all selected contacts. Each edit runs on a fresh copy."""
    row, t, j, due = compile_row(x, y, load(x, y))
    flag = int(command(x, y)[1][0])
    mode, event = first(row, "00", due+55, backend, site=2, vertical=True)
    if event != (due if flag else None):
        raise AssertionError(("natural report", event, flag))
    points = []
    for m in [200, 278, 356]+[390+r for r in residues]:
        dt, dz, shift = crossing(m, table())
        points.append((t+28+dt, j-19+dz, m, shift))
    windows = [(tick, z, 1) for tick, z, _, _ in sorted(points)]
    _, values = sample(row, windows, backend)
    if values != [str(flag)]*len(points):
        raise AssertionError(("wrong contact", values))
    checked = 0
    for tick, z, m, shift in points:
        if flag and m % 78 != 44:
            continue
        _, actual = first(row, "00", due+55, backend, site=2, vertical=True, flip=(tick, z))
        if actual != (None if flag else due+shift):
            raise AssertionError(("edited report", m, actual, due, shift))
        checked += 1
    return mode, event, len(points), checked


if __name__ == "__main__":
    for a, b in (("", ""), ("0", "1"), ("1", "0"), ("01", "01"), ("01", "10")):
        print(repr(a), repr(b), verify_dates(a, b), *replay(a, b))
