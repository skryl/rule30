#!/usr/bin/env python3
"""Scalar replay of an AND gate with a moving output and a stationary alarm."""

from argparse import ArgumentParser
from itertools import product


A = '00001000111000'
B = A + '111111'
PULSE = '0000100011100001'


def pack(bits):
    return int(bits[::-1], 2)


def patch(a, b):
    first = pack(B+A+B) ^ pack(A+B+B)
    second = pack(B+A+B) ^ pack(B+B+A)
    assert not (first & second) and first.bit_count() == second.bit_count() == 10
    return pack(B+A+B) ^ (a*first) ^ (b*second)


def evolve(x, ticks):
    for _ in range(ticks):
        x ^= (x >> 1) | (x >> 2)
    return x


def check(depth):
    for a, b in product((0, 1), repeat=2):
        w = patch(a, b)
        # Packed interval from site -60 to site 153. B tails on both sides.
        sample = pack(3*B) | (w << 60) | (pack(5*B) << 114)
        after = evolve(sample, 12)
        assert ((after ^ sample) >> 75) & 1 == a*b
        if not a*b:
            assert (after ^ sample) & ((1 << 114) - 1) == 0
            for t in range(12):
                y = evolve(sample, t)
                for j in range(134):
                    assert (y >> j) & 65535 != pack(PULSE)
            print(f'{a}{b}   The full row translates. No marker occurs.')
        else:
            # Every cell in each observed cone is included in this larger replay.
            extent = 2*depth + 6
            off = 20*extent
            y = pack(extent*B) | (w << off) | (pack(extent*B) << (off+54))
            for n in range(depth+1):
                y = evolve(y, 12)
                assert (y >> (off-20*n)) & 65535 == pack(PULSE)
            print(f'11   Followed {depth+1} pulses through tick {12+12*depth}.')
            print(f'     Last window starts at site {12-8*depth}.')


def cycle(count):
    # Take the shortest period observed for the right part, from site 0.
    # The 40 right-hand guard cells are restored at every 12-tick phase.
    head = patch(1, 1)
    w = head
    for period in range(1, 65537):
        w = evolve(w | (pack(2*B) << 54), 12) & ((1 << 54)-1)
        if w == head:
            break
    assert w == head
    print(f'Right part returns after {period*12:,} ticks.')
    # Track the first phase differences in a sufficiently long finite strip.
    width = 20
    while True:
        initial = pack((width//20)*B) | (head << width)
        guard = pack(2*B) << (width+54)
        keep = (1 << (width+54)) - 1
        y = initial
        elapsed = 0
        for i in range(count):
            finish = period << i
            for _ in range(finish-elapsed):
                y = evolve(y | guard, 12) & keep
            elapsed = finish
            diff = y ^ initial
            if not diff:
                break
            print(f'Digit {i} at offset {diff.bit_length()-1-width} changes by tick {finish*12:,}.')
        else:
            return
        width *= 2


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--depth', type=int, default=100)
    parser.add_argument('--digits', type=int, default=0)
    args = parser.parse_args()
    check(args.depth)
    if args.digits:
        cycle(args.digits)
