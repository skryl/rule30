"""Replay arrivals, the detector contact and the stationary report.

Use --short to omit the stationary detector and sample the contact alone.
The command stream and its terminal receiver are built independently of
the launch state. All reported values are read from a direct Rule 30 run.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.grid_revisit import grid_revisit_phase_wheel as wheel
from research.general.lamp_stop.octave import (
    CODE, LANE, OPS, PARTS, STATE, action, cap, cost, pair, plate,
)
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_phase import effective
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.hidden_tile.turn import hidden_tile_turn as turn


def origin(deadline, n):
    return wheel.origin(deadline, 0)+297+1224*n


@lru_cache(maxsize=2)
def receiver(program, alarm):
    if not EXE.is_file() or not PIN.is_file():
        raise ValueError("build orbit_fast and hidden_tile_pin first")
    n = len(program)
    deadline = 3552*n+7003
    dock = wheel.Dock(deadline, 95)
    data = wheel.receiver(deadline, 0, alarm=alarm).data
    parts = [part for op in program for part in OPS[op]]+["probe"]
    for k in reversed(parts):
        p = LANE[PARTS[k][0]][0]
        clock = "".join(str(pair(p+13+t)) for t in range(cost(k)))
        data = turn._inverse(data, cost(k), clock)+f"{plate(k):01194b}"[::-1]
    start = origin(deadline, n)-len(data)
    if start % 2 or (alarm and start != -202-4*(dock.date-1)):
        raise AssertionError(("west", start, dock.date))
    return Row(data, start, "01", "0"), dock


def install(i, program, alarm=True):
    if i not in range(8):
        raise ValueError("expected a launch state from 0 to 7")
    row, dock = receiver(tuple(program), alarm)
    return Row(row.data+f"{cap(i):0305b}"[::-1], row.start, row.left, "0"), dock


@dataclass(frozen=True)
class Trace:
    engine: str
    states: tuple[int, ...]
    signal: int
    contact: int
    date: int
    reports: tuple[int, ...] | None


def replay(i, program, *, alarm=True, backend="auto"):
    program = tuple(program)
    row, dock = install(i, program, alarm)
    deadline, j, n = dock.deadline, dock.port, len(program)
    delays = range(LANE["a"][-1]-4+1)
    windows = [(3552*k+r, origin(deadline, n-k)+r, 49)
               for k in range(n+1) for r in delays]
    windows += [(3552*n+2290, j+1542, 1), (deadline, j, 1)]
    alarms = [(t, -194, len(turn.MARKER)) for t in range(dock.date-1, dock.date+2)]
    if alarm:
        windows.extend(alarms)
    engine, values = sample(row, windows, backend)
    read = dict(zip(windows, values, strict=True))
    states = []
    for k in range(n+1):
        for r in delays:
            word = int(read[3552*k+r, origin(deadline, n-k)+r, 49][::-1], 2)
            if effective(word) != pair(4+r):
                idx = LANE["a"].index(4+r)
                width, token = CODE[STATE[(4+r) % 34]]
                if word % (1 << width) != token:
                    raise AssertionError(("pulse", k, r, word))
                states.append(idx)
                break
    expected = [i]
    for op in program:
        expected.append(action(op, expected[-1]))
    if states != expected:
        raise AssertionError(("wrong register values", states, expected))
    signal = int(read[3552*n+2290, j+1542, 1])
    contact = int(read[deadline, j, 1])
    if signal != int(states[-1] == 1) or contact != 1-signal:
        raise AssertionError(("signal", signal, contact))
    reports = None
    if alarm:
        reports = tuple(t for t, p, w in alarms if read[t, p, w] == turn.MARKER)
        if reports != ((dock.date,) if signal else ()):
            raise AssertionError(("alarm", reports))
    return Trace(engine, tuple(states), signal, contact, dock.date, reports)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("state", type=int, choices=range(8))
    parser.add_argument("ops", nargs="*", choices=tuple(OPS))
    parser.add_argument("--short", action="store_true")
    args = parser.parse_args()
    print(replay(args.state, args.ops, alarm=not args.short))
