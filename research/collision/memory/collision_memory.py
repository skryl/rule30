#!/usr/bin/env python3
"""Independent data and address bits in a Rule 30 lookup station."""

from argparse import ArgumentParser
from itertools import product

from research.collision.overview.collision import A, B, PULSE, pack, patch


def initial(data, pairs, horizon):
    # Pad the detector's entire light cone with copies of B.
    copies = (horizon+220)//20
    pad = pack(B*copies)
    suffix = pack(A*3+B*3)
    blank = (0, 0)
    tiles = []
    for d in reversed(data):
        tiles.extend([blank]*7+[(0, d)])
    for pair in pairs:
        tiles.extend([pair]+[blank]*4)
    tiles.append(blank)
    middle = sum((patch(a, b) | (suffix << 54)) << (156*i)
                 for i, (a, b) in enumerate(tiles))
    x = pad | (middle << (20*copies)) | (pad << (20*copies+156*len(tiles)))
    return x, 20*copies+1248*len(data)


def lookup(data, pairs):
    # The bound depends only on the length. Check every tick for a marker.
    assert len(data) == len(pairs)
    horizon = 12+1248*max(0, len(pairs)-1)
    x, origin = initial(data, pairs, horizon+83)
    marker = pack(PULSE)
    for t in range(horizon+1):
        # Packed index i represents physical position i-origin+t.
        if (x >> (origin+12-t)) & 65535 == marker:
            bit = (x >> (origin-110-t)) & 1
            assert (x >> (origin-102-t)) & 1 == 1-bit
            for _ in range(82):
                x ^= (x >> 1) | (x >> 2)
            assert (x >> (origin-21-t-82)) & 7 == 1+2*bit
            x ^= (x >> 1) | (x >> 2)
            assert (x >> (origin-20-t-83)) & 1 == 1-bit
            return t, bit
        x ^= (x >> 1) | (x >> 2)
    return None


def verify(n):
    count = 0
    for length in range(n+1):
        for bits in product((0, 1), repeat=3*length):
            data = bits[:length]
            pairs = list(zip(bits[length:2*length], bits[2*length:]))
            expected = next(((12+1248*k, data[k])
                             for k, (a, b) in enumerate(pairs) if a and b), None)
            result = lookup(data, pairs)
            assert result == expected, (bits, result, expected)
            count += 1
    print(f'Checked every triple of bit strings through length {n} ({count:,} cases).')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('data', nargs='?', default='100110')
    parser.add_argument('a', nargs='?', default='101011')
    parser.add_argument('b', nargs='?', default='010111')
    parser.add_argument('--check', type=int, metavar='N')
    options = parser.parse_args()
    if options.check is not None:
        verify(options.check)
        return
    if len({len(options.data), len(options.a), len(options.b)}) > 1 or \
            set(options.data+options.a+options.b)-{'0', '1'}:
        parser.error('use three binary strings of equal length')
    data = list(map(int, options.data))
    pairs = list(zip(map(int, options.a), map(int, options.b)))
    result = lookup(data, pairs)
    if result is None:
        print('No joint 1. The detector stays silent forever.')
    else:
        t, bit = result
        print(f'First marker at tick {t}. Data bit {(t-12)//1248} is {bit}.')
        print(f'Site -20 has {bit} at tick {t+82} and {1-bit} at tick {t+83}.')


if __name__ == '__main__':
    main()
