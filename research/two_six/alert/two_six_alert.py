"""A four-cell stationary report through tick 13 and serial Rule 30 output."""
import argparse

from research.two_ray.overview.two_ray import State
from research.two_six.overview.two_six import initial
from research.two_six.cell.two_six_cell import sense
from research.two_six.chain.two_six_chain import bus, decode, frame, load, undo

# Indexed by the two candidate halt bits, zero-exit bit first.
CODES = (33133439, 32027479, 33133582, 25235380)


def header(yes, no, a, b):
    if a and b:
        raise ValueError("invalid launch bits")
    return CODES[2*yes+no] | (a << 25) | (b << 26) | ((not a) << 27)


def prepare(pairs):
    """Install all later data before adding either of the test inputs."""
    n = 16*len(pairs)
    hi = header(*pairs[1], 0, 0)
    guards = []
    for _ in range(13):
        guards.append(hi & 3)
        hi = frame(hi)
    data = load(pairs)
    for g in reversed(guards):
        data = undo(data, n, g)
    return data


def install(table, record):
    pairs = tuple(bus(table, record))
    q, digits = record
    a, b = sense(table[q][0], digits[0] if digits else 0)
    n = len(pairs)
    return prepare(pairs) | (header(*pairs[1], a, b) << (16*n)), n


def probe(bits, count, flip=False):
    """Sample the fixed word 1001 at sites 0 to 3 through tick 13."""
    times = []
    low = -19-16*count
    for t in range(14):
        if t == 1 and flip:
            bits ^= 1 << (5-low)
        if ((bits >> (-low-t)) & 15) == 9:
            times.append(t)
        if t < 13:
            bits = frame(bits)
    return times, bits


def finish(bits, count):
    """The first data selector is ready immediately on tick 13."""
    for k in range(count):
        for _ in range(8):
            bits = frame(bits)
        yield bits >> (16*(count-k-1)+4) & 1


def cycle(table, record, flip=False):
    bits, n = install(table, record)
    times, at13 = probe(bits, n, flip)
    result = decode(finish(at13, n), len(table))
    if times != ([13] if result.halt else []):
        raise AssertionError("receiver and emitted record disagree")
    return times, result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=0)
    parser.add_argument("y", type=int, nargs="?", default=1)
    parser.add_argument("--flip", action="store_true", help="flip only site 6 at tick 1")
    args = parser.parse_args()
    table = (("decY", 1, 0), ("halt",))
    record = initial(table, State(0, args.x, args.y))
    times, result = cycle(table, record, args.flip)
    print("receiver hits through tick 13", times)
    print(result)


if __name__ == "__main__":
    main()
