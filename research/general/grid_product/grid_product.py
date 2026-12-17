"""Replay the fixed Rule 30 port and the tested prefix/suffix matrices.

Run as python -m research.general.grid_product.grid_product from the repository.
Each bit of a packed integer in a parity test is one ordinary input. The only
intervention is in the optional local sensitivity test for the keep bit.
"""

import argparse
from dataclasses import dataclass

from research.general.grid_wire import grid_wire as g


@dataclass(frozen=True)
class Instruction:
    side: int
    keep: int
    data: int

    def apply(self, old):
        return self.data ^ (self.keep & old)


def branch(x):
    return int(x[2] == (x[3] | x[4]))


def instruction(x):
    """Use only the six physical neighbors of site 1."""
    u, v = x[2], x[3] | x[4]
    offset = branch(x)
    arg, side = x[-offset], x[offset - 1]
    masks = {
        (0, 0): (1 - side, 1 - side, 1),
        (1, 0): (1 - side, 1, 1 - side),
        (0, 1): (1 - side, 0, 1),
        (1, 1): (side, 0, side),
    }
    left, right, target = masks[u, v]
    keep = arg ^ right
    return Instruction(side, keep, x[-2] ^ target ^ (left & keep))


def base(m):
    return 112 * m + 9


def program(m, data, tape):
    """Start with the fixed packet and use three more literals per update."""
    if len(data) != 3 or len(tape) % 3:
        raise ValueError("use a three-bit packet and whole three-bit input blocks")
    begin = base(m)
    x = next(g.run(g.packet(m, data, tape), begin + len(tape), -2, 4)).advance(begin)
    for t in range(0, len(tape), 3):
        op = instruction(x)
        y = x.advance(3)
        yield begin + t, x[1], branch(x), op, y[1]
        x = y


def toggle_word(n, i):
    """Truth table column i in low-bit-first binary assignment order."""
    span = 1 << i
    word = ((1 << span) - 1) << span
    for _ in range(i + 1, n):
        span *= 2
        word |= word << span
    return word


def evolve(row, ticks):
    """Shrink an exact cone of truth tables, one ordinary Rule 30 tick at a time."""
    for _ in range(ticks):
        row = [a ^ (b | c) for a, b, c in zip(row, row[1:], row[2:])]
    return row


def lanes(m, data, variables, ticks, lo, hi):
    """Assign trailing tape positions in parallel, leaving other literals at zero."""
    if len(data) != 3 or ticks < 0 or hi < lo:
        raise ValueError("invalid cone")
    if len(set(variables)) != len(variables) or any(i < 0 for i in variables):
        raise ValueError("the variables must be distinct trailing tape positions")
    n = len(variables)
    if n > 21:
        raise ValueError("packed replay supports at most 21 variables")
    mask = (1 << (1 << n)) - 1
    source = g.packet(m, data)
    west = lo - ticks
    row = [mask if source(i) else 0 for i in range(west, hi + ticks + 1)]
    for i, digit in enumerate(variables):
        site = -base(m) - digit
        if west <= site <= hi + ticks:
            row[site - west] ^= toggle_word(n, i)
    return evolve(row, ticks), mask


def sensitive(row, mask):
    """Seven consecutive sites from -2 through 4, with site 1 at index three."""
    other = row.copy()
    other[3] ^= mask
    return evolve(row, 3)[0] ^ evolve(other, 3)[0]


def trial(m, data, length, h, i, j, signal):
    """Raw parity for one entry of the rank test, using zero for unspecified bits."""
    if signal not in ("port", "branch", "keep") or not (0 <= i <= length and 0 <= j <= length):
        raise ValueError("invalid test entry")
    r = 0 if signal == "port" else 2
    start = base(m) + 2 * length + 4 + r
    if 2**h < start:
        raise ValueError("choose a power of two at least as large as the start")
    s = 2**h + 1 - start + j
    pair = 2 * (length - i) + 1
    variables = [pair, pair + 1] + [pair + 3 + 2 * k for k in range(i + s)]
    date = start + 2 * s
    if signal == "port":
        result = lanes(m, data, variables, date, 1, 1)[0][0]
    elif signal == "branch":
        (u, v, w), mask = lanes(m, data, variables, date - 1, 2, 4)
        result = mask ^ u ^ (v | w)
    else:
        # Include both settings of the second incoming tape digit at date - 1.
        variables.append(date - base(m))
        row, mask = lanes(m, data, variables, date - 1, -2, 4)
        result = sensitive(row, mask)
    return result.bit_count() % 2


def matrix(length, h, signal, indices=None, m=0, data="110"):
    if indices is None:
        indices = range(length + 1)
    return [[trial(m, data, length, h, i, j, signal) for j in indices] for i in indices]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tape", default="110001111001001011011010")
    parser.add_argument("--data", default="110")
    parser.add_argument("--distance", type=int, default=0)
    args = parser.parse_args()
    print("tick old address side keep data next")
    for t, old, addr, op, out in program(args.distance, args.data, args.tape):
        print(f"{t:4} {old:3} {addr:7} {op.side:4} {op.keep:4} {op.data:4} {out:4}")
    print("Common cut after 20 literals on the zero-distance 110 packet")
    print("Instruction numbers 9, 11, 13")
    for signal in ("branch", "keep"):
        print(signal)
        for row in matrix(8, 5, signal, (1, 4, 7)):
            print(*row)


if __name__ == "__main__":
    main()
