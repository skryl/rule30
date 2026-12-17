"""A generated 1 and a generated 0 govern the same cyclic-tag appendant."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD, board as holly
from research.hidden_tile.holly_six.hidden_tile_holly_six import (
    ANCHOR, MARK, SENSOR, SPATIAL, START, TAPES, VERTICAL, Trace, command, positions, take,
)
from research.general.orbits.orbits import sample

APPENDANTS = ("11", "1", "", "01", "1", "01", "")
LOOP = ("1", "11", "11", "1", "01", "1", "01")


def cut(cycle, head):
    if cycle < 0 or head not in (0, 1):
        raise ValueError("expected a nonnegative cycle number and a generated bit")
    return 7*cycle+(1 if head else 4)


def source(turns, edit=None):
    """Tapes after sampling each turn, with the edited digit at its boundary."""
    if turns < 1:
        raise ValueError("expected a positive number of turns")
    change = None if edit is None else cut(*edit)
    if change is not None and change >= turns:
        raise ValueError("edit must precede the final boundary")
    history = ["1"]
    for k in range(turns):
        if k == change:
            w = history[-1]
            if w != str(int(edit[1]))+"1":
                raise AssertionError("not the selected generated pair")
            history[-1] = str(1-edit[1])+"1"
        v = take(history[-1], APPENDANTS[k % 7])
        if v not in TAPES:
            raise AssertionError("overflow")
        history.append(v)
    return tuple(history)


@lru_cache(maxsize=1)
def board(turns, backend="auto", right="0"):
    if turns < 1:
        raise ValueError("expected a positive number of turns")
    # Include an extra card so the cone of every sensor read is covered.
    return holly([command(APPENDANTS[k % 7]) for k in range(turns+1)],
                 TAPES.index("1"), backend, right=right)


def replay(turns=5, *, edit=None, backend="auto", right="0"):
    """Run exactly one cone. An optional (cycle, head) flips site 4 alone."""
    x = board(turns, backend, right)
    change = None if edit is None else cut(*edit)
    if change is not None and change >= turns:
        raise ValueError("edit must precede the final boundary")
    flip = None if change is None else (PERIOD*change, 4)
    windows = [(t, SENSOR, 1) for t in range(PERIOD*turns)]
    for k in range(turns):
        t = PERIOD*k
        windows.extend(((t, 4, 4), (t+ANCHOR, START, len(SPATIAL)), (t+MARK-1, -851, 3)))
    windows.append((turns*PERIOD, 4, 4))
    windows.sort(key=lambda w: w[0])
    name, samples = sample(x, windows, backend, flip=flip)
    column = "".join(w for w in samples if len(w) == 1)
    frames = [w for w in samples if len(w) != 1]
    # orbit_fast samples before the edit. Verify the original head first.
    if change is not None:
        before = frames[3*change]
        if before[0] != str(1-edit[1]) or before[2:] != "10":
            raise AssertionError(("unstable pair", before))
        frames[3*change] = str(int(edit[1]))+before[1:]
    actual = tuple(TAPES[int(v[0]+v[2]+v[3], 2)] for v in frames[::3])
    expected = source(turns, edit)
    if actual != expected:
        raise AssertionError((actual, expected))
    for k, (v, p, g) in enumerate(zip(actual, frames[1::3], frames[2::3])):
        if (p == SPATIAL) != (v == ""):
            raise AssertionError(("spatial word", k))
        if (g, column[k*PERIOD+MARK]) != (("100", "1") if v else ("101", "0")):
            raise AssertionError(("heartbeat", k))
    alarms = tuple(positions(column, VERTICAL))
    if alarms != tuple(PERIOD*k+ANCHOR for k, w in enumerate(actual[:-1]) if not w):
        raise AssertionError(("vertical word", alarms))
    return Trace(name, actual, column, alarms)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--turns", type=int, default=11)
    parser.add_argument("--cycle", type=int, default=0)
    args = parser.parse_args()
    normal = replay(args.turns)
    for head in (1, 0):
        run = replay(args.turns, edit=(args.cycle, head))
        print("Changed site 4 on tick", cut(args.cycle, head)*PERIOD)
        print(" -> ".join(w or "ε" for w in run.tapes))
        print("Alarm starts", run.alarms)
        print("Changed samples at site -850", [t for t, (a, b) in
                                                enumerate(zip(normal.sensor, run.sensor)) if a != b])
