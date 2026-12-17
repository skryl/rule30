"""Run seven cyclic appendants on all eight three-bit inputs and the empty tape."""
from research import REPO_ROOT
from argparse import ArgumentParser
from ast import literal_eval
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, starts
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import OPS, PERIOD, pack_turn, packet
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

APPENDANTS = ("00", "1", "00", "11", "01", "10", "11")
BOOKS = (("000", "001", "010", "011", "", "100", "101", "110", "111"),
         ("0000", "1100", "10", "0100", "", "01", "1000", "11", "00"),
         ("0001", "11", "1", "0", "", "000", "01", "100", "1001"),
         ("001", "", "100", "1", "", "0000", "00", "00100", ""),
         ("0011", "01", "0100", "11", "", "", "0", "000", ""),
         ("1", "", "100", "", "", "", "011", "00", "101"),
         ("0", "0110", "10", "", "", "0010", "", "", "11"))
EXTRA = {9: ((0,), (0, 0, 0), True), 12: ((0, 0, 0, 0), (), True),
         17: ((), (0, 0, 2), False), 19: ((0,), (2, 0), False),
         20: ((0, 2), (0,), False)}
CONTROL = (5, 2, 3, 5, 9, 2, 5, 17, 20, 5, 8, 2, 5, 19, 12, 5, 12, 2, 5, 12, 20)
TICKS = 3*PERIOD


@lru_cache(maxsize=1)
def taps():
    text = (REPO_ROOT/"Rule30"/"HiddenTileHollyNineSevenRead.lean").read_text()
    return literal_eval(text.split("def positions : List (List Tap) := ", 1)[1].split("\n\n", 1)[0])


def read_raw(k, rows):
    """Sample five data/presence pairs. Only the cursor selects their sites."""
    cells = "".join(rows[k*TICKS+ANCHOR+t][j+51] for t, j in taps()[k%7])
    data, present = cells[::2], cells[1::2]
    length = present.count("1")
    if present != "1"*length+"0"*(5-length) or any(v != "0" for v in data[length:]):
        raise AssertionError(("inconsistent cells", k, data, present))
    return data[:length]


def source(w, k):
    """An independent reference for the queue operation."""
    return w[1:]+(APPENDANTS[k%7] if w.startswith("1") else "")


@lru_cache(maxsize=3)
def west(steps, backend):
    # Cover the final alarm word as well as the last register sample.
    y = ""
    for k in reversed(range(3*steps+1)):
        op = CONTROL[k%21]
        visit = EXTRA[op] if op in EXTRA else (*OPS[op], op == 8)
        y = pack_turn(*visit, y, backend)
    return y


@dataclass(frozen=True)
class Trace:
    backend: str
    words: tuple
    phases: tuple
    alarms: tuple
    column: str


def replay(w, steps=7, *, backend="auto", right="0"):
    if w not in BOOKS[0] or steps < 0:
        raise ValueError("expected a three-bit word or empty tape and a nonnegative step count")
    y = west(steps, backend)
    i = BOOKS[0].index(w)
    row = Row(y+packet(i), -len(y), right=right)
    end = steps*TICKS+ANCHOR+len(VERTICAL)
    points = [(t, SENSOR, 1) for t in range(end)]
    points.extend((k*TICKS, 0, 11) for k in range(steps+1))
    points.extend((k*PERIOD+ANCHOR, START, len(SPATIAL)) for k in range(3*steps+1))
    points.extend((k*TICKS+offset, -835, 360) for k in range(steps+1) for offset in (1008, 1009))
    points.sort()
    actual, values = sample(row, points, backend)
    column = "".join(v for (_, j, _), v in zip(points, values) if j == SENSOR)
    spatial = tuple(t for (t, j, _), v in zip(points, values) if j == START and v == SPATIAL)
    rows = {t: v for (t, j, _), v in zip(points, values) if j == -835}
    words, phases, expected = [], [], []
    for (t, j, _), v in zip(points, values):
        if j != 0:
            continue
        k = t//TICKS
        i, = (r for r in range(9) if v.startswith(packet(r)))
        current = read_raw(k, rows)
        if current != w or current != BOOKS[k%7][i] or (not w) != (i == 4):
            raise AssertionError((t, i, current, w))
        if column[t+MARK] != str(int(bool(w))):
            raise AssertionError(("heartbeat", t+MARK))
        if not w:
            expected.append(t+ANCHOR)
        phases.append(i)
        words.append(current)
        w = source(w, k)
    alarms = tuple(starts(column))
    if tuple(expected) != alarms or spatial != alarms:
        raise AssertionError((expected, alarms, spatial))
    return Trace(actual, tuple(words), tuple(phases), alarms, column)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", help="three bits or an empty string")
    parser.add_argument("--steps", type=int, default=7)
    args = parser.parse_args()
    try:
        tr = replay(args.tape, args.steps)
    except ValueError as exc:
        parser.error(str(exc))
    print("step    tick    phase    tape    heartbeat")
    for k, (i, w) in enumerate(zip(tr.phases, tr.words)):
        print(f"{k:4d} {k*TICKS:8d} {i:7d}    {w or 'ε':7s} {tr.column[k*TICKS+MARK]}")
    print("alarm starts", tr.alarms)
    print(tr.backend)


if __name__ == "__main__":
    main()
