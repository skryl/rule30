"""Find the shortest tiling of a whole Rule 30 row by a blank and one other word."""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def tiling(bits, width):
    """Normalize at the first high. Return (tile, logical word), or None."""
    row = binary(bits).strip("0")
    if width < 2 or not row:
        raise ValueError("need a width of at least two and a nonzero row")
    return _try(row, width)


def _try(row, width):
    tile = row[:width].ljust(width, "0")
    blank = "0" * width
    logical = []
    for start in range(0, len(row), width):
        w = row[start:start + width].ljust(width, "0")
        if w == tile:
            logical.append("1")
        elif w == blank:
            logical.append("0")
        else:
            return None
    return tile, "".join(logical)


def shortest(bits):
    """Search by width without using the theorem's lower bound."""
    row = binary(bits).strip("0")
    if not row:
        raise ValueError("need a nonzero row")
    for width in range(2, max(len(row), 2) + 1):
        answer = _try(row, width)
        if answer is not None:
            return answer
    raise AssertionError("the entire occupied interval fits in one block")


def replay(seed, times, backend="auto"):
    """Grow the physical board once and inspect the moving occupied interval."""
    data = binary(seed).strip("0")
    if not data:
        raise ValueError("need a nonzero seed")
    ticks = sorted(set(times))
    engine, rows = sample(Row(data), [(t, -t, len(data)+2*t) for t in ticks], backend)
    return engine, [(t, row, *shortest(row)) for t, row in zip(ticks, rows)]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("seed", nargs="?", default="1")
    parser.add_argument("--ticks", type=int, nargs="+", default=[0, 1, 2, 8, 15, 16, 64])
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, data = replay(args.seed, args.ticks, args.backend)
    print("runner", engine)
    print("  tick    span   width   logical word     nonblank tile")
    for t, row, tile, logical in data:
        print(f"{t:6} {len(row):7} {len(tile):7}   {logical:16} {tile}")


if __name__ == "__main__":
    main()
