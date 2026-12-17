"""Load three literal tape cells and compare their autonomous clock signals."""

from functools import lru_cache

from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD, SPIN, load, turn, word
from research.hidden_tile.holly_six.hidden_tile_holly_six import (
    ANCHOR, MARK, RULES, SENSOR, SPATIAL, START, TAPES, VERTICAL, Trace, positions, source, take,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

ENCODE = (0, 1, 2, 6, 4, 7, 5, 3)
PINS = (72, 73, 78)
DELAY = 156


def command(appendant):
    table = [4]*8
    for i, tape in enumerate(TAPES):
        next_tape = take(tape, appendant)
        if next_tape in TAPES:
            table[ENCODE[i]] = ENCODE[TAPES.index(next_tape)]
    return tuple(table)


@lru_cache(maxsize=1)
def _start(turns, backend):
    y = ""
    for k in reversed(range(turns)):
        y = turn(command(RULES[k % len(RULES)]), y, backend)
    return load((SPIN,)*12, y, backend)


def board(w, turns, backend="auto", right="0"):
    if w not in TAPES or turns < 1:
        raise ValueError("choose a represented tape and a positive number of turns")
    raw = 2876 + sum(int(b) << (j-72) for j, b in zip(PINS, w))
    y = _start(turns, backend)
    return Row(y+word(raw, 12), 72-len(y), right=right)


def replay(w, turns=4, backend="auto", right="0"):
    """Evaluate one exact cone, including every tick of the 156-tick startup."""
    row = board(w, turns, backend, right)
    expected = source(w, turns)
    windows = [(t, SENSOR, 1) for t in range(DELAY+PERIOD*turns)]
    for k in range(turns):
        t = DELAY+k*PERIOD
        windows.extend(((t, 4, 4), (t+ANCHOR, START, len(SPATIAL)), (t+MARK-1, -851, 3)))
    windows.append((DELAY+turns*PERIOD, 4, 4))
    windows.sort(key=lambda a: a[0])
    name, data = sample(row, windows, backend)
    column = "".join(v for v in data if len(v) == 1)
    extra = [v for v in data if len(v) > 1]
    states = tuple(TAPES[ENCODE.index(int(v[0]+v[2]+v[3], 2))] for v in extra[::3])
    if states != expected:
        raise AssertionError(("state", states, expected))
    for k, (tape, panel, gate) in enumerate(zip(states, extra[1::3], extra[2::3])):
        if (panel == SPATIAL) != (tape == ""):
            raise AssertionError(("spatial word", k))
        beat = column[DELAY+k*PERIOD+MARK]
        if (gate, beat) != (("100", "1") if tape else ("101", "0")):
            raise AssertionError(("gate", k))
    hits = tuple(positions(column, VERTICAL))
    targets = tuple(DELAY+k*PERIOD+ANCHOR for k, tape in enumerate(states[:-1]) if not tape)
    if hits != targets:
        raise AssertionError(("vertical word", hits, targets))
    return Trace(name, states, column, hits)


def main():
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--turns", type=int, default=4)
    args = parser.parse_args()
    quiet = replay("111", args.turns)
    alarm = replay("101", args.turns)
    print(f"{quiet.backend}, identical installation except site 73")
    for x in (quiet, alarm):
        print(" → ".join(w or "ε" for w in x.tapes))
        print("Alarm starts", x.alarms)
    misses = [i for i, (a, b) in enumerate(zip(quiet.sensor, alarm.sensor)) if a != b]
    print("Different ticks at site −850", misses)


if __name__ == "__main__":
    main()
