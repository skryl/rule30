"""Period-17 arrays and the 137-cell NAND cascade in Rule 30.

Each hex digit encodes a truth table read low bit first. Initial digits
use only constants, literals and their complements. Array sites increase
from left to right in these strings.
"""
from itertools import product

S = ("00f0f00f0f00ff0ffff0ffff00f0000f000fff0f00f0f0faaa55ffaf0f50550"
     "aaa5afaa5afaa55a5335a535faa5a55a5a5a500ffaf0a5af5ff55")
R = ("00f0f00f0f00ff0ffff0ffff00f0000f000fff0f00f0f0f333ccff3f0fc0cc0"
     "333c3f33c3f33cc3c55c3c5cf33c3cc3c3c3c00ff3f03c3fcffcc")
TILE = S + R
TAPS = (0, 83, 200, 80, 77, 42, 192, 82, 84, 76, 41, 189, 78, 198, 73, 1)


def seed(x, y):
    """One independent 232-site tile for operands x and y."""
    if x not in (0, 1) or y not in (0, 1):
        raise ValueError("expected two bits")
    return tuple((int(c, 16) >> (2*x+y)) & 1 for c in TILE)


def evolve(word):
    """One ordinary Rule 30 step on the possible centers of a finite word."""
    return tuple(30 >> (4*a + 2*b + c) & 1 for a, b, c in zip(word, word[1:], word[2:]))


def check():
    """Check the 17-tick return for every pair of neighboring tiles."""
    assert len(TILE) == 232 and set(TILE) <= set("0fc3a5")
    tiles = [seed(x, y) for x, y in product(range(2), repeat=2)]
    assert all(row[:34] == tiles[0][:34] for row in tiles)
    for tile, neighbor in product(tiles, repeat=2):
        row = tile + neighbor[:34]
        for _ in range(17):
            row = evolve(row)
        assert row == tile
    rows = [row + tiles[0][:34] for row in tiles]
    trace = []
    for tick in range(18):
        trace.append("".join(format(sum(row[j] << i for i, row in enumerate(rows)), "x")
                             for j in range(len(TILE))))
        rows = list(map(evolve, rows))
    assert trace[0] == TILE == trace[17]
    assert "".join(trace[6][j] for j in TAPS) == "0123456789abcdef"
    assert trace[7][82] == "e"
    return trace


def patch(x, y, c):
    """Little-endian 137-site patch, the initial input of TileCascade.lean."""
    if any(i not in (0, 1) for i in (x, y, c)):
        raise ValueError("expected three bits")
    return (0x14f1b4f7b82d3deca50daf150e213deca50 ^ (x << 93) ^
            (0xe42d497ddffd2935000000000000000 if y else 0) ^ (3 if c else 0))


def cascade(x, y, c, right=0):
    """Read at laboratory sites 104 and 101 with the patch starting at 0."""
    if right < 0:
        raise ValueError("expected a nonnegative packed right extension")
    row = patch(x, y, c) | (right << 137)
    for tick in range(1, 102):
        row ^= (row >> 1) | (row >> 2)
        if tick == 85:
            z = (row >> 19) & 1
            assert z == 1 - (x & y)
            assert (row & 0xffffff) == 0x36ca50 ^ (z << 19) ^ (3*c) ^ (0xe00000*z)
    assert (row & 1) == 1 - (z & c)
    return z, row & 1


if __name__ == "__main__":
    check()
    print("Six-tick taps in truth-table order", *TAPS)
    print("x y c  first  second")
    for a, b, d in product(range(2), repeat=3):
        first, second = cascade(a, b, d)
        print(f"{a} {b} {d}  {first:5}  {second:6}")
