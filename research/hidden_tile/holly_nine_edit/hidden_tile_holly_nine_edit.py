"""Test the causal link between the live queue head and the stationary alarm."""
from argparse import ArgumentParser

from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, starts
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import packet
from research.hidden_tile.holly_nine_seven.hidden_tile_holly_nine_seven import TICKS, read_raw, replay, west
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def diagnostic(lap=0, *, backend="auto"):
    if lap < 0:
        raise ValueError("expected a nonnegative lap")
    base = 28*lap
    steps = base+5
    tick = (base+1)*TICKS
    y = west(steps, backend)
    row = Row(y+packet(7), -len(y))
    points = [(t, SENSOR, 1) for t in range(steps*TICKS+ANCHOR+len(VERTICAL))]
    points.extend((k*TICKS+offset, -835, 360) for k in range(base, steps+1)
                  for offset in (1008, 1009))
    points.extend((k*TICKS+ANCHOR, START, len(SPATIAL)) for k in range(base, steps+1))
    points.append((tick, 5, 1))
    points.sort()
    # The engine samples first, then flips the cell for subsequent evolution.
    actual, values = sample(row, points, backend, flip=(tick, 5))
    column = "".join(v for (_, j, _), v in zip(points, values) if j == SENSOR)
    rows = {t: v for (t, j, _), v in zip(points, values) if j == -835}
    spatial = tuple(t for (t, j, _), v in zip(points, values) if j == START and v == SPATIAL)
    words = tuple(read_raw(k, rows) for k in range(base, steps+1))
    if values[points.index((tick, 5, 1))] != "1":
        raise AssertionError("expected a live high")
    if words != ("110", "0000", "000", "00", "0", ""):
        raise AssertionError(words)
    if tuple(starts(column)) != spatial or spatial != (steps*TICKS+ANCHOR,):
        raise AssertionError("unexpected alarm")
    ref = replay("110", steps, backend=backend)
    delta = [t for t, (a, b) in enumerate(zip(ref.column, column)) if a != b]
    if delta != [steps*TICKS+MARK] or column[delta[0]] != "0":
        raise AssertionError("unexpected sensor change")
    return actual, tick, words, delta[0]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lap", type=int, default=0)
    args = parser.parse_args()
    try:
        actual, tick, words, missing = diagnostic(args.lap)
    except ValueError as exc:
        parser.error(str(exc))
    print("External diagnostic at tick", tick, "clears site 5")
    print(" → ".join(w or "ε" for w in words))
    print("First missing high at", missing)
    print(actual)


if __name__ == "__main__":
    main()
