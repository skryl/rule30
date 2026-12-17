"""One independent address mark on a stored Rule 30 tape."""
import argparse

from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.overview.hidden_tile import _phase
from research.hidden_tile.spark.hidden_tile_spark import MARK, cone, update


def install(word, address=None):
    """Install the same finite data regardless of which pin is selected."""
    binary(word)
    if address is not None and address < 0:
        raise ValueError("negative address")
    tiles = [f"{_phase(b, 15):026b}"[::-1] for b in (0, 1)]
    background = tiles[0][2:] + tiles[0][:2]
    size = len(word) if address is None else max(address + 1, len(word))
    data = list(background * (15 * size))
    for k, letter in enumerate(word):
        offset = 390*k + 102
        data[offset:offset+52] = tiles[int(letter)] * 2
    if address is not None:
        pin = 390*address + 137
        assert data[pin] == "0"
        data[pin] = "1"
    return Row("".join(data), 0, background[::-1], background)


def first_hit(row, ticks):
    """Compare sites 2 through 8 on every row of a finite light cone."""
    if ticks < 0:
        raise ValueError("negative time bound")
    left = min(2-ticks, row.start)
    right = max(8+ticks, row.start+len(row.data)-1)
    bits = cone(row, left, right)
    for t in range(ticks+1):
        if ((bits >> (2-left)) & 127) == MARK:
            return t
        bits = update(bits)
        left += 1
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", type=binary)
    parser.add_argument("address", type=int)
    parser.add_argument("--ticks", type=int)
    args = parser.parse_args()
    stop = 919+2652*args.address if args.ticks is None else args.ticks
    hit = first_hit(install(args.word, args.address), stop)
    print(f"First hit at tick {hit}" if hit is not None else f"No hit through tick {stop}")
