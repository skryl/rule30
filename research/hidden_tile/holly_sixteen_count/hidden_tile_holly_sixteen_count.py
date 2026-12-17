"""Replay a ten-state countdown with a physical missing-high signal."""

from argparse import ArgumentParser

from research.hidden_tile.holly_sixteen_ten.hidden_tile_holly_sixteen_ten import (
    BEAT, MESSAGE, PERIOD, SENSOR, TAPS, packet, turn, word,
)
from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

COUNT = (0, 0, 0, 1, 1, 6, 4, 8, 8, 1)
DEADLINE = (0, 1, 1, 2, 2, 4, 3, None, None, 2)


def matches(bits):
    """Find every complete 4,096-tick alarm pattern, with no supplied offsets."""
    pattern = "".join("0" if t == 690 else str(stock(817+10*t)) for t in range(4096))
    hits = []
    start = 0
    while True:
        found = bits.find(pattern, start)
        if found < 0:
            return tuple(hits)
        hits.append(found)
        start = found+1


def replay(i, turns=5, *, backend="auto", right="0", full=False):
    """State evolution is compared against raw four-cell reads and the oscillator."""
    if i not in range(10) or turns < 1:
        raise ValueError("expected a state from 0 to 9 and a positive visit count")
    y = ""
    for _ in range(turns):
        y = turn(y, backend, command=512408)
    row = Row(y + packet(i), -len(y), right=right)
    points, checks, pulses = [], [], []
    states = [i]
    for k in range(turns):
        t = PERIOD*k
        checks.append((len(points), word(TAPS[i], 4)))
        points.append((t, 9, 4))
        if full:
            pulses.append(len(points))
            points.extend((t+u, SENSOR, 1) for u in range(PERIOD-301))
        else:
            pulses.append(len(points))
            points.append((t+BEAT, SENSOR, 1))
        checks.append((len(points), word(MESSAGE[i], 38)))
        points.append((t+PERIOD-301, 132, 38))
        if full:
            points.extend((t+u, SENSOR, 1) for u in range(PERIOD-301, PERIOD))
        i = COUNT[i]
        states.append(i)
    checks.append((len(points), packet(i)))
    points.append((PERIOD*turns, 0, len(packet(i))))
    actual, values = sample(row, points, backend)
    for j, expected in checks:
        if expected != values[j]:
            raise AssertionError((points[j], expected, values[j]))
    if full:
        seen = "".join(v for (_, j, _), v in zip(points, values, strict=True) if j == SENSOR)
        highs = seen[BEAT::PERIOD]
    else:
        seen = ""
        highs = "".join(values[p] for p in pulses)
    if full and matches(seen) != tuple(k*PERIOD+653 for k, j in enumerate(states[:-1]) if j == 0):
        raise AssertionError("wrong unclocked alarm pattern")
    if highs != "".join("1" if j else "0" for j in states[:-1]):
        raise AssertionError((states, highs))
    return actual, tuple(states), highs, seen


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--turns", type=int, default=5)
    parser.add_argument("--full", action="store_true", help="scan the entire fixed-column trace")
    args = parser.parse_args()
    print("input  states                           site −749 at each beat")
    try:
        for i in range(10):
            actual, states, highs, bits = replay(i, args.turns, full=args.full)
            path = " → ".join(map(str, states))
            extra = f"    detector starts {matches(bits)}" if args.full else ""
            print(f"{i:5d}  {path:33s}{highs}{extra}")
    except ValueError as exc:
        parser.error(str(exc))
    print(actual)


if __name__ == "__main__":
    main()
