"""Serial two-counter update with one physical choice for the entire record.

Coordinates follow the right-moving frame. The live command travels left
eight physical sites per output. The preparation uses only the data pairs.
"""
import argparse
from typing import NamedTuple

from research.two_ray.overview.two_ray import EXAMPLE, State, validate
from research.two_six.overview.two_six import initial
from research.two_six.cell.two_six_cell import sense


def frame(bits):
    return bits ^ ((bits >> 1) | (bits >> 2))


def inverse_byte(out, guard):
    bits = guard << 8
    for i in range(7, -1, -1):
        bits |= (((out ^ frame(bits)) >> i) & 1) << i
    return bits & 255


BACK = tuple(tuple(inverse_byte(v, g) for v in range(256)) for g in range(4))


def undo(out, width, guard):
    """Recover width bits below two known sites. Here width is a multiple of 8."""
    bits = 0
    for i in range(width-8, -1, -8):
        b = BACK[guard][out >> i & 255]
        bits |= b << i
        guard = b & 3
    return bits


def word(yes, no):
    return 31505 ^ (290 if yes else 0) ^ (27784 if no else 0)


def load(pairs):
    cells = width = 0
    for pair in reversed(pairs):
        w = word(*pair)
        boundary = []
        h = w
        for _ in range(8):
            boundary.append(h & 3)
            h = frame(h)
        for guard in reversed(boundary):
            cells = undo(cells, width, guard)
        cells |= w << width
        width += 16
    return cells


def seed(pairs, a, b):
    if a and b:
        raise ValueError("invalid launch inputs")
    n = 16*len(pairs)
    start = undo(load(pairs), n, 1)
    return start | (1 | (a << 1) | (b << 2) | ((not a) << 3)) << n


def stream(bits, count, change=None):
    """Flip one live command at a chosen handoff in an alternate trajectory."""
    if change is not None and not 0 <= change < count:
        raise ValueError("handoff outside bus")
    bits = frame(bits)
    for k in range(count):
        top = 16*(count-k)
        if k == change:
            bits ^= 1 << top
        for _ in range(8):
            bits = frame(bits)
        yield (bits >> (top-12)) & 1


def pack(swap, d):
    return 2*(d % 3)+d//3 if swap else d


def unpack(swap, d):
    return 3*(d % 2)+d//2 if swap else d


def ports(op, a, b, c):
    """Success bit and trit. Neither combines digits or uses the test result."""
    if op == "incX":
        return a//3, b % 3
    if op == "incY":
        return b % 2, a//2
    if op == "decX":
        return c % 2, b//2
    if op == "decY":
        return b//3, c % 3
    return b % 2, b//2


def bus(table, record):
    q, digits = record
    validate(table, State(q, 0, 0))
    if any(not 0 <= b < 6 for b in digits):
        raise ValueError("invalid digit")
    op, *args = table[q]
    swap = op in ("incY", "decX")
    yes, no = (args[0], args[-1]) if args else (q, q)
    yield swap, swap
    yield table[yes][0] == "halt", table[no][0] == "halt"
    for i in range(len(table)):
        yield i == yes, i == no
    data = (0, *digits, 0, 0)
    for i in range(len(digits)+1):
        a, b, c = data[i:i+3]
        lo, hi = ports(op, a, b, c)
        keep = pack(swap, b)
        yield lo, keep & 1
        yield hi & 1, keep >> 1 & 1
        yield hi >> 1, keep >> 2


def install(table, record):
    pairs = tuple(bus(table, record))
    q, digits = record
    return seed(pairs, *sense(table[q][0], digits[0] if digits else 0)), len(pairs)


class Result(NamedTuple):
    halt: bool
    pc: int
    digits: tuple


def decode(bits, labels):
    swap, alarm, *body = bits
    if sum(body[:labels]) != 1:
        raise ValueError("invalid one-hot label")
    data = body[labels:]
    triples = zip(data[::3], data[1::3], data[2::3], strict=True)
    values = tuple(unpack(swap, a+2*b+4*c) for a, b, c in triples)
    if any(d >= 6 for d in values):
        raise ValueError("invalid digit")
    return Result(bool(alarm), body[:labels].index(1), values)


def cycle(table, record, flip=False):
    bits, size = install(table, record)
    return decode(stream(bits, size, 0 if flip else None), len(table))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=2)
    parser.add_argument("y", type=int, nargs="?", default=1)
    parser.add_argument("--flip", action="store_true", help="change only the first command cell")
    args = parser.parse_args()
    record = initial(EXAMPLE, State(0, args.x, args.y))
    bits, n = install(EXAMPLE, record)
    outputs = tuple(stream(bits, n, 0 if args.flip else None))
    print(f"{16*n+4} sites, {n} outputs, last tick {1+8*n}")
    print("bits", "".join(map(str, outputs)))
    print(decode(outputs, len(EXAMPLE)))


if __name__ == "__main__":
    main()
