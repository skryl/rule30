"""One period-101 launch for all 16 phase delays and all distances."""

from argparse import ArgumentParser
from functools import cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.launch.tag_relay_apex_launch import START, TICKS, load, pulse

DELAY = (18, 24, 14, 27, 10, 0, 2, 20, 16, 3, 12, 21, 11, 13, 25, 22)
PATCH = word(0xD60AC6A9250A5EB4, 64)
WEST = "".join(str(stock(-3909-r)) for r in range(101))


def panel(n):
    """Stock and patch in increasing site order after the 662-tick launch."""
    if n < 148:
        raise ValueError("distance parameter must be at least 148")
    return "".join(str(stock(75+j)) for j in range(-1738-9*n, -64))+PATCH


@cache
def shared(backend="auto"):
    """Construct the 3,967 shared sites once, independently of distance."""
    y = "".join(str(stock(75+j)) for j in range(-3984, -64))+PATCH
    z = load(y, backend)
    if z[:-3967] != "".join(str(stock(59+j)) for j in range(-5291, -3967)):
        raise AssertionError("failed period-101 seam")
    return z[-3967:]


def board(i, *, right="0", backend="auto"):
    if i not in range(16):
        raise ValueError("expected a phase in 0..15")
    return Row(shared(backend)+word(PHASES[i], WIDTHS[i]), -3967, WEST, right)


def point(n, k):
    return 2162+10*n+9*k, n-881+11*k


def replay(i, n=148, *, right="0", backend="auto"):
    """Read a launch, every scheduled candidate and the full receiver handoff."""
    if n < 148:
        raise ValueError("distance parameter must be at least 148")
    row = board(i, right=right, backend=backend)
    date, site = point(n, 0)
    points = [(TICKS, START, 400)]
    points.extend((*point(n, k), 1) for k in range(28))
    points.extend((date+t, site+t, 2) for t in range(9*DELAY[i]))
    points.append((date+9*DELAY[i], site+9*DELAY[i], 2*DELAY[i]+2))
    points.sort()
    actual, data = sample(row, points, backend)
    if data[0] != pulse(i):
        raise AssertionError(("launch", i))
    first = [s for s in data if len(s) == 1].index("0")
    if first != DELAY[i]:
        raise AssertionError(("arrival", i, first))
    for (t, _, width), value in zip(points[1:], data[1:]):
        if width == 1:
            continue
        target = "".join(str(stock(93+11*(t-date)+j)) for j in range(width))
        if t == date+9*first:
            target = target[:-2]+"0"+target[-1]
        if value != target:
            raise AssertionError(("contact", i, t, value, target))
    return actual, first, *point(n, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--distance", type=int, default=148)
    parser.add_argument("--right", default="0")
    args = parser.parse_args()
    print("phase  delay   tick   site")
    for phase in range(16):
        engine, d, t, j = replay(phase, args.distance, right=args.right)
        print(f"{phase:5}  {d:5}  {t:5}  {j:5}")
    print(engine)
