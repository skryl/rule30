"""Send nine register phases to distinct offsets on the same eastbound lane."""
from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import PHASES, SPIN, WIDTHS, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload, stock
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

DELAY = (0, 4, 9, 1, 7, 10, 8, 3, 6)
SEND = (SPIN,)*18 + (280019,)


@lru_cache(maxsize=6)
def west(n, backend):
    if n < 64:
        raise ValueError("choose at least 64 eastward steps")
    plate = "".join(str(stock(13+i)) for i in range(-594-9*n, -24))
    gate = preload(plate+word(0xbbab41, 24), 640, (0,), backend)
    return load(SEND, gate+"0"*1280, backend)


def replay(i, n=64, *, backend="auto", right="0"):
    """Use one western program for every phase. Stop at the first low."""
    if i not in range(9):
        raise ValueError("choose a phase from 0 to 8")
    y = west(n, backend)
    row = Row(y+word(PHASES[i], WIDTHS[i]), -len(y), right=right)
    points = [(1398+10*n+9*k, n-835+11*k, 1) for k in range(11)]
    actual, values = sample(row, points, backend)
    k = values.index("0")
    if k != DELAY[i]:
        raise AssertionError(("arrival", i, k))
    return actual, k, points[k][0], points[k][1]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--distance", type=int, default=64)
    args = parser.parse_args()
    print("phase   delay    tick    site")
    try:
        for i in range(9):
            actual, k, t, j = replay(i, args.distance)
            print(f"{i:5d} {k:7d} {t:7d} {j:7d}")
    except ValueError as exc:
        parser.error(str(exc))
    print(actual)


if __name__ == "__main__":
    main()
