"""Send sixteen moving register phases to thirteen delays on one eastbound lane."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS, west
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

DELAY = (10, 14, 11, 4, 9, 15, 2, 12, 11, 12, 13, 8, 13, 7, 6, 0)
SYMBOLS = tuple(sorted(set(DELAY)))
ENTRY = tuple(DELAY.index(d) for d in SYMBOLS)


@lru_cache(maxsize=12)
def panel(distance):
    if distance < 80:
        raise ValueError("expected a distance of at least 80")
    return ("".join(str(stock(11+j)) for j in range(-897-9*distance, -24)) +
            word(0x70a566, 24))


def replay(i, distance=80, *, steps=0, right="0", backend="auto"):
    """Read the first low among the sixteen scheduled samples."""
    if i not in range(16):
        raise ValueError("expected a phase from 0 to 15")
    control = west(steps, panel(distance), backend)
    row = Row(control + word(PHASES[i], WIDTHS[i]), -len(control), right=right)
    points = [(16*steps+1458+10*distance+9*k, -7*steps+distance-736+11*k, 1)
              for k in range(16)]
    actual, values = sample(row, points, backend)
    delay = values.index("0")
    if delay != DELAY[(i+steps) % 16]:
        raise AssertionError(("wrong delay", delay, i, steps))
    return actual, delay, points[delay][0], points[delay][1]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--distance", type=int, default=80)
    parser.add_argument("--steps", type=int, default=0)
    args = parser.parse_args()
    print("phase  delay  tick   site")
    try:
        for i in range(16):
            actual, d, t, j = replay(i, args.distance, steps=args.steps)
            print(f"{i:5d}  {d:5d}  {t:4d}  {j:5d}")
    except ValueError as exc:
        parser.error(str(exc))
    print(actual)


if __name__ == "__main__":
    main()
