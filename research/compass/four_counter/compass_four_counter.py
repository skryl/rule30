"""A Rule 30 two-register machine with a four-state X and an unbounded Y."""
import argparse
from dataclasses import dataclass

from research.compass.four.compass_four import COUNTER, RAYS, TICKS, WIDTH, state
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PLACE = ((5, 7), (0, 6), (1, 3), (4, 2))
BASE = Row(state(COUNTER, 8))


def rank(x, y):
    """Round of the canonical encoding, counted from the seed (1, 0)."""
    if not 0 <= x < 4 or y < 0:
        raise ValueError("expected 0 <= X < 4 and Y >= 0")
    return 8*(y//2) + PLACE[x][y % 2]


def advance(x, y):
    """Independent arithmetic specification."""
    new_x = (x - 1 if x % 2 and y % 2 else x + 1) % 4
    new_y = y + 1 if x == 0 else y ^ 1 if x == 2 else y
    return new_x, new_y


def install(x, y, backend="auto"):
    """Exact finite patch, moved back to the initial reference frame."""
    tick = TICKS * rank(x, y)
    _, (cells,) = sample(BASE, [(tick, -tick, 2*tick + WIDTH)], backend)
    return Row(cells, -2*tick)


def clipped(row, depth, rounds):
    """Successive windows on rays [-depth, 54) with a blank right exterior.

    The least significant bit is the leftmost ray. In this moving frame
    nothing left of the requested interval can affect its future.
    """
    if depth < 0 or rounds < 0 or row.right != "0" or row.start + len(row.data) > WIDTH:
        raise ValueError("expected nonnegative limits and blank exterior from ray 54")
    word = sum(row[i] << (i + depth) for i in range(-depth, WIDTH))
    for i in range(rounds + 1):
        yield word
        if i < rounds:
            for _ in range(TICKS):
                word ^= (word >> 1) | (word >> 2)


@dataclass(frozen=True)
class Reader:
    taps: tuple
    correction: tuple

    def read(self, bit):
        """The only input is a function that reads the requested cell."""
        d, b, a, c = map(bit, RAYS)
        x = 2*a + d
        phase = 8*c + PLACE[x][b]
        groups = 0
        for i, (j, table) in enumerate(zip(self.taps, self.correction)):
            if bit(j) != table[16*groups + phase]:
                groups += 1 << i
        return x, 4*groups + 2*c + b


def calibrate(width, base=BASE):
    """Build fixed taps and correction tables for Y modulo 4 * 2**width."""
    if width < 0:
        raise ValueError("width must be nonnegative")
    if width == 0:
        return Reader((), ())
    depth = max(16, 2*width)
    while True:
        windows = list(clipped(base, depth, 16 << (width - 1)))
        mask = (1 << depth) - 1
        indexes = [((windows[16 << i] ^ windows[0]) & mask).bit_length() - 1
                   for i in range(width)]
        if min(indexes) >= 0:
            break
        depth *= 2
    tables = tuple(bytes(w >> k & 1 for w in windows[:16 << i])
                   for i, k in enumerate(indexes))
    return Reader(tuple(k - depth for k in indexes), tables)


def replay(x, y, count, width, backend="auto"):
    """Sample one autonomous run beginning at an arbitrary installed pair."""
    if count < 0:
        raise ValueError("round count must be nonnegative")
    reader = calibrate(width)
    depth = -min(reader.taps, default=0)
    row = install(x, y, backend)
    windows = [(n*TICKS, n*TICKS - depth, WIDTH + depth) for n in range(count + 1)]
    _, cells = sample(row, windows, backend)
    for n, raw in enumerate(cells):
        decoded = reader.read(lambda j: int(raw[j+depth]))
        expected = x, y % (4 << width)
        if decoded != expected or raw[depth+6:] != BASE.data[6:]:
            raise AssertionError((n, decoded, expected, raw))
        yield n*TICKS, x, y, decoded[1], raw[:depth]
        x, y = advance(x, y)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", nargs="?", type=int, default=1)
    parser.add_argument("y", nargs="?", type=int, default=0)
    parser.add_argument("--rounds", type=int, default=32)
    parser.add_argument("--width", type=int, default=4)
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "avx512", "avx2", "scalar", "python"])
    args = parser.parse_args()
    print("    tick  X       Y  decoded Y  negative rays (increasing)")
    for tick, x, y, residue, cells in replay(args.x, args.y, args.rounds, args.width,
                                             args.backend):
        print(f"{tick:8d}  {x}  {y:6d}  {residue:9d}  {cells}")
