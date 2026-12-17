#!/usr/bin/env python3
"""Replay an integer dot product selecting a bit of an independent array."""

from argparse import ArgumentParser
from itertools import product

from research.collision.overview.collision import A, B, PULSE, pack, patch


PACKETS = {
    'A': 'BBBBABABBABAABBAAAA',
    'B': 'BBBAABBABABBABABAAA',
    'P': 'BBAABBBABABBABABAAA',
}


def group(a, b):
    selector = 'B' if a else 'A'
    delay = 'P' if b else 'B'
    return selector+'B'+('B'+delay)*5+'B'+selector


def tile(bit):
    return format(patch(0, bit), '054b')[::-1]+A*3+B*3


def initial(data, pairs):
    n = len(pairs)
    assert len(data) == n+1
    base = 3024*n
    guards = base//20+2
    horizon = base+96*guards+156*n
    # All physical offsets depend only on n.
    data_end = 12-base-96*guards
    memory = ''.join(tile(d) for d in reversed(data))
    code = ''.join(group(a, b) for a, b in pairs)
    commands = ''.join(A if t == 'A' else B for c in reversed(code) for t in PACKETS[c])
    assert len(commands) == 4564*n
    middle = memory+tile(0)*guards+commands+PULSE
    # Crop once to the full detector cone. Add a B tail at each end.
    padding = B*((horizon+320)//20)
    origin = len(padding)+len(memory)-data_end
    row = padding+middle+padding
    low = origin-horizon-200
    high = origin+horizon+200
    assert 0 <= low and high <= len(row)
    return pack(row[low:high]), origin-low, horizon


def lookup(data, pairs):
    x, origin, horizon = initial(data, pairs)
    marker = pack(PULSE)
    for t in range(horizon+1):
        # Packed index i represents physical site i-origin+t.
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
    raise AssertionError('no marker')


def check(data, pairs):
    result = lookup(data, pairs)
    k = sum(a*b for a, b in pairs)
    base = 3024*len(pairs)
    expected = base+96*(base//20+2)+156*k, data[k]
    assert result == expected, (data, pairs, expected, result)
    return result


def verify(n):
    count = 0
    for length in range(n+1):
        for bits in product((0, 1), repeat=3*length+1):
            data = bits[:length+1]
            pairs = list(zip(bits[length+1:2*length+1], bits[2*length+1:]))
            check(data, pairs)
            count += 1
    print(f'Checked every pair of vectors and data array through length {n} ({count:,} cases).')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('data', nargs='?', default='0010')
    parser.add_argument('a', nargs='?', default='101')
    parser.add_argument('b', nargs='?', default='111')
    parser.add_argument('--check', type=int, metavar='N')
    options = parser.parse_args()
    if options.check is not None:
        verify(options.check)
        return
    if len(options.data) != len(options.a)+1 or len(options.a) != len(options.b) or \
            set(options.data+options.a+options.b)-{'0', '1'}:
        parser.error('use three binary strings of lengths n+1, n and n')
    data = list(map(int, options.data))
    pairs = list(zip(map(int, options.a), map(int, options.b)))
    t, bit = check(data, pairs)
    print(f'First marker at tick {t}. Selected bit {bit}.')
    print(f'Site -20 has {bit} at tick {t+82} and {1-bit} at tick {t+83}.')


if __name__ == '__main__':
    main()
