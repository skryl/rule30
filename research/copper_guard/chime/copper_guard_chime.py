"""Finite replays of Chime's seam, phase translation and stationary alarm.

The example uses small time and displacement values. The stride and
compilation for the full two-counter family are covered by Lean.
"""

from research.compass_queue.flare.compass_queue_flare import bit, LEFT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def stock(header=""):
    wall = "".join(bit(17-j) for j in range(143))
    return Row("00001101"+"1"+binary(header)+"1", 6, wall)


def install(ticks, shift, header="", backend="auto"):
    if min(ticks, shift) < 0:
        raise ValueError("negative time or displacement")
    first = shift-247-40*ticks
    last = shift+15+len(header)
    query = [(ticks, first+ticks-shift, last-first+1)]
    _, (data,) = sample(stock(header), query, backend)
    return Row(data, first, LEFT)


def flag(window):
    """The fixed one-row test, from site -11 through site 12."""
    if len(window) != 24:
        raise ValueError("expected exactly 24 cells")
    a = int(binary(window)[::-1], 2)
    b = a
    for _ in range(11):
        b ^= (b >> 1) | (b >> 2)
    return (((a >> 11) ^ b) & 3) != 0


def replay(ticks, shift, header="", duration=64, backend="auto"):
    if duration < 1:
        raise ValueError("nonpositive duration")
    board = install(ticks, shift, header, backend)
    queries = [(t, -11, 24) for t in range(duration+11)]
    name, rows = sample(board, queries, backend)
    _, original = sample(stock(header),
                         [(ticks+t, i+ticks-shift, w) for t, i, w in queries], backend)
    if rows != original:
        raise AssertionError("master column mismatch")
    alarms = [t for t in range(duration) if rows[t][11:13] != rows[t+11][11:13]]
    if alarms != [t for t in range(duration) if flag(rows[t])]:
        raise AssertionError("temporal and one-row rules disagree")
    if ticks <= shift and alarms:
        raise AssertionError("alarm inside protected plate")
    return name, alarms


if __name__ == "__main__":
    for ticks in (96, 128, 160, 192, 256):
        engine, events = replay(ticks, 128, "001000000000", 256)
        print(engine, ticks, "column", ticks-128, "hits", len(events), "first", events[:4])
