"""A signed pair of targets saves one query at each shared boundary.

The program asks whether a product of 2**depth bijections carries x to
z. Each variable command is one unaltered matrix entry. See PERMUTE.md.
"""
from argparse import ArgumentParser

from research.general.complexity import graph_alarm, matrix

# Each row is (program, action on 0..4, inverse hue, prepared hue).
# Programs read p and q independently. Only the characters 0,1 are fixed.
SPIN = (1, 2, 1, 2)
CODES = (
    (
        ("0q0000qq0q00q0q", "01234", 0, 0),
        ("00q0q00p0p00000", "32104", 1, 2),
        ("1q0q00p0p010000", "10324", 2, 3),
        ("01001q00q0p10p1", "23014", 3, 1),
    ),
    (
        ("0q0000qq0q00q0q", "01234", 0, 0),
        ("q0pq0q00pq00q0q", "12034", 2, 1),
        ("q0qq0q00pq00p0q", "20134", 1, 2),
        ("0q0000qq0q00q0q", "01234", 0, 0),
    ),
    (
        ("0q0000qq0q00q0q", "01234", 0, 0),
        ("00001q00q0p00p1", "43210", 1, 3),
        ("q00q0p00pq0000q", "10243", 2, 1),
        ("0010q0q00p0p100", "34201", 3, 2),
    ),
    (
        ("0q0000qq0q00q0q", "01234", 0, 0),
        ("1q0pq0qq0p10qq0", "14230", 2, 1),
        ("1q0qq0qq0p10qp0", "40231", 1, 2),
        ("0q0000qq0q00q0q", "01234", 0, 0),
    ),
)


def size(n, depth):
    if n < 1 or depth < 0:
        raise ValueError("expected positive width and nonnegative depth")
    return 15*(((2*n+1)**(depth+1)-1)//(2*n)) + 1


def pin(n, depth, x, positive, negative, j, *, mode=0, hue=1):
    """One instruction of a signed query, excluding the final zero."""
    width = size(n, depth)-1
    if not (0 <= x < n and 0 <= j < width and 0 <= mode < 4 and 0 <= hue < 4):
        raise ValueError("invalid start, instruction, mode or hue")
    if any(z is not None and not 0 <= z < n for z in (positive, negative)):
        raise ValueError("target outside the layer")
    layer = 0
    for d in reversed(range(depth)):
        width = (width-15)//(2*n+1)
        step, digit = divmod(j, width)
        if step == 2*n+1:
            # Undo the contribution of the complete list of destinations.
            prep = CODES[mode][hue][3]
            symbol = CODES[mode][prep][0][digit]
            if symbol in "01":
                return int(symbol)
            return int((negative if symbol == "p" else positive) is not None)
        j = digit
        y, side = divmod(step, 2)
        if side == 0:
            # Inverse for the preceding candidate and forward for the next.
            positive = y if y < n else None
            negative = y-1 if y else None
            hue = SPIN[mode]
            mode = (mode+1) % 4
        else:
            x = y
            layer += 1 << d
            hue = CODES[mode][hue][3]
    symbol = CODES[mode][hue][0][j]
    if symbol in "01":
        return int(symbol)
    target = positive if symbol == "p" else negative
    return 0 if target is None else (layer, x, target)


def command(n, depth, x, z, j):
    """A constant or a single adjacency bit. Reads no matrix entries."""
    if not 0 <= x < n or not 0 <= z < n:
        raise ValueError("invalid endpoint")
    return 0 if j == size(n, depth)-1 else pin(n, depth, x, z, None, j)


def commands(tables, x, z):
    """Check the permutation promise and stream the projected bits."""
    count = len(tables)
    if count == 0 or count & (count-1):
        raise ValueError("expected a power of two layers")
    n, d = len(tables[0]), count.bit_length()-1
    labels = list(range(n))
    if any(sorted(row) != labels for row in tables):
        raise ValueError("each layer must be a permutation")
    for j in range(size(n, d)):
        key = command(n, d, x, z, j)
        if isinstance(key, int):
            yield key
        else:
            t, a, b = key
            yield int(tables[t][a] == b)


def examples(three=False):
    if three:
        # A cycle, a swap, the inverse cycle and a final optional swap.
        prefix = [(1, 2, 0), (0, 2, 1), (2, 0, 1)]
        yield [*prefix, (0, 2, 1)], 0, 2, True
        yield [*prefix, (0, 1, 2)], 0, 2, False
    else:
        yield [(1, 0), (0, 1)], 0, 1, True
        yield [(1, 0), (1, 0)], 0, 1, False


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--three", action="store_true", help="four layers of three labels")
    cli.add_argument("--alarm", action="store_true", help="stationary receiver layout")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    for tables, x, z, expected in examples(args.three):
        data = commands(tables, x, z)
        if args.alarm:
            engine, limit, hit = graph_alarm.watch(data, args.backend)
            print(engine, tables, "through", limit, "first", hit, flush=True)
            got = hit is not None
        else:
            engine, tick, site, got = matrix.run(data, args.backend)
            print(engine, tables, "tick", tick, "site", site, "raw", got, flush=True)
        if got != expected:
            raise AssertionError("destination mismatch")


if __name__ == "__main__":
    main()
