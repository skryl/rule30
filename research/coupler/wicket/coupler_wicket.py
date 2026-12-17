"""Stationary one-bit entry to a committed Flare front, replayed on a full cone."""

from research.compass_queue.flare.compass_queue_flare import bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

LEFT = "".join(bit(1-j) for j in range(143))


def masks():
    """Eight-site projected reachability, allowing either eastern bit each tick."""
    states = {w for w in range(256) if w % 32 == 6 or w % 16 == 10 or
              w % 64 == 62 or w % 128 == 94}
    yield sum(1 << w for w in states)
    for t in range(11):
        west = int(bit(1+39*t))
        states = {((2*x+west) ^ (x | (x >> 1))) % 256
                  for w in states for x in (w, w+256)}
        yield sum(1 << w for w in states)


def mounted(tail="", n=0, right="0"):
    if n < 0:
        raise ValueError("negative link count")
    return Row("0101"+tail, 14+13*n, LEFT, right)


def replay(row, ticks, backend="auto"):
    """Check the one-site alarm and return the first low index and arrival tick."""
    if ticks < 0:
        raise ValueError("negative horizon")
    a = row.start
    used, rows = sample(row, [(t, 0, a+6) for t in range(ticks+1)], backend)
    k = next((t//11 for t in range(0, ticks+1, 11) if rows[t][a+3] == "0"), None)
    if k is not None and rows[11*k][a:] != "011011":
        raise AssertionError(("low without full trigger", k, rows[11*k]))
    end = None if k is None else 11*k+2*a+7
    column = "".join(v[0] for v in rows)
    t = column.find("010")
    first = None if t < 0 else t+2
    if first != (end if end is not None and end <= ticks else None):
        raise AssertionError(("alarm", k, first, end))
    return used, k, first


def veto(row, k, backend="auto"):
    """Diagnostic only. Raise site a+3 upon a known first low and watch site zero."""
    a = row.start
    queries = [(t, 0, 1) for t in range(11*k+2*a+18)]
    _, values = sample(row, queries, backend, flip=(11*k, a+3))
    return "010" not in "".join(values)
