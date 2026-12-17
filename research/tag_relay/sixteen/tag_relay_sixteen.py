"""Launch sixteen distinct Holly Four labels on one eastbound stock lane."""

from argparse import ArgumentParser

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

DELAY = (7, 15, 19, 17, 5, 8, 14, 10, 1, 3, 18, 16, 6, 0, 13, 11)
PATCH = word(0x3328ACE3678B2E86, 64)
GUARD = word(0x106028913CAF6E5E7CC87, 81)
WEST = "".join(str(stock(-59-j)) for j in range(101))


def board(i):
    """The same 175-site patch length and backgrounds at every distance."""
    if i not in range(16):
        raise ValueError("expected a label in 0..15")
    return Row(PATCH+words()[0][i].ljust(30, "0")+GUARD, -64, WEST, "0")


def rail(n):
    if n < 98:
        raise ValueError("the distance parameter must be at least 98")
    return -1133-9*n


def point(n, k):
    return 974+10*n+9*k, n-159+11*k


def replay(i, n=98, *, backend="auto", row=None):
    """Read the packet, every sample up to the first low and the receiver contact."""
    root = rail(n)
    if row is None:
        row = board(i)
    date = 974+10*n
    points = [(1, 1, 26)]
    points.extend((*point(n, k), 1) for k in range(20))
    points.extend((t, root+t, 2) for t in range(date, date+9*DELAY[i]))
    points.append((date+9*DELAY[i], root+date+9*DELAY[i], 2*DELAY[i]+2))
    points.sort()
    actual, data = sample(row, points, backend)
    packet = int("".join(data[0][j] for j in (0, 6, 18, 25)), 2)
    if packet != words()[1][i]:
        raise AssertionError(("initial display", i, packet))
    first = [s for s in data if len(s) == 1].index("0")
    if first != DELAY[i]:
        raise AssertionError(("delay", i, first))
    for (t, _, width), value in zip(points[1:], data[1:]):
        if width == 1:
            continue
        target = "".join(str(stock(93+11*(t-date)+j)) for j in range(width))
        if t == date+9*first:
            target = target[:-2]+"0"+target[-1]
        if value != target:
            raise AssertionError(("receiver", i, t, value, target))
    return actual, packet, first, *point(n, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--distance", type=int, default=98)
    args = parser.parse_args()
    print("phase  bits  delay   tick   site")
    for index in range(16):
        name, v, k, t, j = replay(index, args.distance)
        print(f"{index:5}  {v:04b} {k:6} {t:6} {j:6}")
    print(name)
