"""Search for the 22 program toggles using ordinary finite Rule 30 cones.

Only the shared 38-bit starting segment is assumed. Each 32-bit group
represents all five-cell inputs for one candidate. The enumeration order
is independent of the stored witness for a particular target function.
"""

import argparse
from functools import cache

from research.general.grid_product import grid_product as gp
from research.general.grid_wire import grid_wire as g


START = "10110111011010100000000001011100110010"


@cache
def base(width):
    """Vary width program bits in parallel with the five physical inputs."""
    bits = 5 + width
    mask = (1 << (1 << bits)) - 1
    packet = g.packet(0, "000", "0" + START)
    row = [packet(i) * mask for i in range(-74, 79)]
    arguments = [gp.toggle_word(bits, j) for j in range(5)]
    for j, value in enumerate(arguments):
        row[4 - j] = value
    for j in range(width):
        row[26 - j] ^= gp.toggle_word(bits, j + 5)
    return row, mask, arguments


def batch(start, width):
    """Report valid programs among the 2**width words beginning at start."""
    if not 0 <= width <= 15 or start % (1 << width) or not 0 <= start < (1 << 22):
        raise ValueError("choose an aligned block of at most 32768 programs")
    seed, mask, (x, y, z, r, v) = base(width)
    row = seed.copy()
    for j in range(width, 22):
        if start >> j & 1:
            row[26 - j] ^= mask
    first = gp.evolve(row, 71)  # sites -3 through 7
    second = gp.evolve(first, 2)
    final = gp.evolve(second, 2)
    a = z ^ (x & y)
    fail = (first[4] ^ x) | ((first[5] | first[6]) ^ mask)
    fail |= (second[2] ^ a) | ((second[3] | second[4]) ^ (x | y)) | (second[4] ^ x)
    fail |= final[2] ^ a
    target = final[0] ^ (a & r) ^ v
    # The same eight-bit table must work on all four settings of r and v.
    blocks = 1 << width
    errors = fail.to_bytes(4 * blocks, "little")
    outputs = target.to_bytes(4 * blocks, "little")
    for j in range(0, 4 * blocks, 4):
        if errors[j:j + 4] == bytes(4) and outputs[j:j + 4] == bytes([outputs[j]]) * 4:
            yield start + j // 4, outputs[j]


def search(width, count):
    if not 0 <= width <= 15 or not 0 <= count <= (1 << (22 - width)):
        raise ValueError("request outside the 22-bit program space")
    for j in range(count):
        yield from batch(j << width, width)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=10, help="log2 of programs per block")
    parser.add_argument("--count", type=int, default=32, help="number of blocks")
    parser.add_argument("--all", action="store_true", help="check every 22-bit word")
    args = parser.parse_args()
    if args.all:
        args.count = 1 << (22 - args.width)
    valid = {}
    total = 0
    for code, table in search(args.width, args.count):
        total += 1
        if table not in valid:
            valid[table] = code
            print(f"0x{table:02x}  " + f"{code:022b}"[::-1])
    print(f"Checked {args.count << args.width:,} programs")
    print(f"Found {total:,} valid programs for {len(valid)} different tables")


if __name__ == "__main__":
    main()
