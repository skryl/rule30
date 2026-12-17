#!/usr/bin/env python3
"""A physical register chooses a sequence of lookups before the station reports."""

from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.collision.overview.collision import A, B, PULSE, pack


START = '0000100001001001'
ZERO = '0110110010111001'
ONE = PULSE


def expand(text):
    return ''.join(A if c == 'A' else B for c in text)


SOURCE = (expand('BBAABBABABABAAABB'), expand('BBAABABBAABAAABBB'))
FLAG = (4*B, START + (4*B)[16:])
LAG = expand('BBAABBBABABAAAABB')
EMIT = expand('BBBBABABABBAAABB')
WORD = (expand('BABAAABBB'), expand('BBAAAABBB'))


class Record(NamedTuple):
    low: int
    high: int
    weight: int = 0

    def table(self):
        # The input bits affect disjoint intervals of 142 and 184 cells.
        return expand(('BBAABABB' if self.high else 'BBAABBAB') +
                      ('ABABABAAABB' if self.low else 'AABABBAAABB'))

    def bits(self):
        return LAG*(5*self.weight) + self.table()


class Seed(NamedTuple):
    patch: str
    start: int
    base: int
    guards: int
    horizon: int
    front: int

    def cone(self):
        padding = B*((self.horizon + 320)//20)
        origin = len(padding)-self.start
        low = origin-self.horizon-200
        high = origin+self.horizon+200
        extended = padding+self.patch+padding
        assert 0 <= low and high <= len(extended)
        return pack(extended[low:high]), origin-low


def initial(flags, source, records, data):
    n = len(flags)
    assert n == len(source)
    base = 732 + sum(216+900*r.weight for r in records)
    limit = 1 + sum(2*r.weight for r in records)
    guards = (2*base+240*n+60*limit)//60+2
    front = 12+60*guards-base
    start = front-156*(guards+len(data))
    horizon = base+96*guards+156*(4*max(n-1, 0)+limit)
    patch = (''.join(WORD[d] for d in reversed(data)) + WORD[0]*guards +
             EMIT + LAG*2 + ''.join(r.bits() for r in reversed(records)) +
             ''.join(SOURCE[d]+FLAG[f] for f, d in zip(flags, source)))
    return Seed(patch, start, base, guards, horizon, front)


def report(seed):
    # The detector uses fixed sites every tick. No flags, addresses or table
    # values are available to this loop.
    x, origin = seed.cone()
    marker = pack(PULSE)
    for t in range(seed.horizon+1):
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


def check(flags, source, records, data):
    seed = initial(flags, source, records, data)
    result = report(seed)
    if 1 not in flags:
        assert result is None
        return None
    # Independent specification, consulted only after the Rule 30 orbit.
    k = flags.index(1)
    d = source[k]
    index = 4*k
    for r in records:
        d = (r.low, r.high)[d]
        index += 2*r.weight*d
    index += d
    expected = seed.base+96*seed.guards+156*index, data[index]
    assert result == expected, (flags, source, records, data, result, expected)
    return index, *result


def verify():
    count = 0
    for bits in product((0, 1), repeat=6):
        check([bits[0]], [bits[1]], [Record(*bits[2:4])], list(bits[4:]))
        count += 1
    for flags in product((0, 1), repeat=2):
        for source in product((0, 1), repeat=2):
            check(flags, source, [], [0, 1, 1, 1, 1, 0])
            count += 1
    for bit in (0, 1):
        check([1], [bit], [Record(1, 0, 1), Record(1, 0)], [0, 1, 0, 1])
        count += 1
    print(f'Checked {count} runs including every one-flag, one-table input.')


def parse_record(s):
    bits, _, weight = s.partition(':')
    if len(bits) != 2 or set(bits)-{'0', '1'} or weight and not weight.isdigit():
        raise ValueError
    return Record(int(bits[0]), int(bits[1]), int(weight or '0'))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('flags', nargs='?', default='1')
    parser.add_argument('source', nargs='?', default='0')
    parser.add_argument('data', nargs='?', default='01')
    parser.add_argument('tables', nargs='*', metavar='LH[:WEIGHT]')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        verify()
        return
    if len(args.flags) != len(args.source) or set(args.flags+args.source+args.data)-{'0','1'}:
        parser.error('use equal-length flag and source strings, followed by a binary data array')
    try:
        records = [parse_record(s) for s in args.tables]
    except ValueError:
        parser.error('use two bits for each table, optionally followed by : and a weight')
    flags, source, data = (list(map(int, s)) for s in (args.flags, args.source, args.data))
    minimum = 4*max(len(flags)-1, 0)+2+sum(2*r.weight for r in records)
    if len(data) < minimum:
        parser.error(f'use at least {minimum} data bits to include every possible address')
    result = check(flags, source, records, data)
    if result is None:
        print('No flag. The detector stays silent forever.')
    else:
        index, t, bit = result
        print(f'First marker at tick {t}. Data bit {index} is {bit}.')
        print(f'Site -20 has {bit} at tick {t+82} and {1-bit} at tick {t+83}.')


if __name__ == '__main__':
    main()
