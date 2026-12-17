#!/usr/bin/env python3
"""Read the first joint 1 on a stationary sixteen-site Rule 30 window."""

from argparse import ArgumentParser
from itertools import product

from research.collision.overview.collision import A, B, PULSE, pack, patch


def initial(pairs, horizon):
    # Input pairs are in physical order, starting at site zero.
    count = (horizon+40+19)//20
    pad = pack(B*count)
    suffix = pack(A*3+B*3)
    middle = sum((patch(a, b) | (suffix << 54)) << (156*i)
                 for i, (a, b) in enumerate(pairs))
    return pad | (middle << (20*count)) | (pad << (20*count+156*len(pairs))), 20*count


def first(pairs):
    # Run far enough for even the rightmost gate to reach the alarm.
    # No input values are inspected when setting this horizon.
    horizon = 36+240*max(0, len(pairs)-1)
    x, origin = initial(pairs, horizon)
    marker = pack(PULSE)
    for t in range(horizon+1):
        # At time t index i in x represents physical position i-origin+t.
        if ((x >> (origin-4-t)) & 65535) == marker:
            return t
        x ^= (x >> 1) | (x >> 2)
    return None


def verify(n):
    count = 0
    for length in range(n+1):
        for pairs in product(product((0, 1), repeat=2), repeat=length):
            tick = first(pairs)
            expected = next((36+240*k for k, (a, b) in enumerate(pairs) if a and b), None)
            assert tick == expected, (pairs, tick, expected)
            count += 1
    print(f'Checked every pair of bit strings through length {n} ({count:,} cases).')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('a', nargs='?', default='101011')
    parser.add_argument('b', nargs='?', default='010111')
    parser.add_argument('--check', type=int, metavar='N')
    options = parser.parse_args()
    if options.check is not None:
        verify(options.check)
        return
    if len(options.a) != len(options.b) or set(options.a + options.b) - {'0', '1'}:
        parser.error('use two binary strings of equal length')
    pairs = list(zip(map(int, options.a), map(int, options.b)))
    print(options.a, options.b, sep='\n')
    t = first(pairs)
    if t is None:
        print('No joint 1. The detector stays silent forever.')
    else:
        print(f'First report at tick {t}. First joint 1 at index {(t-36)//240}.')


if __name__ == '__main__':
    main()
