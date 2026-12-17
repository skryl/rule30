#!/usr/bin/env python3
"""Two literal Rule 30 inputs with a traveling NAND shift and a Y toggle."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.traveling_nand.front import tick
from research.general.traveling_nor.front_nor import carrier, inverse

WIDTH = {'N': 1963, 'T': 243}
TIME = {'N': 1560, 'T': 195}
BOOT = 687


@lru_cache(maxsize=None)
def strip(op):
    """Packed command and reference signal, rightmost bits most significant."""
    size = 2457 + WIDTH[op]
    raw = carrier() >> (4750-size)
    if op == 'T':
        return raw
    rows = [raw]
    for _ in range(25):
        rows.append(tick(rows[-1]))
    value = rows[-1] ^ (3828 << (size-2494))
    for row in reversed(rows[:-1]):
        for i in range(size-2483, -1, -1):
            row ^= (((tick(row) ^ value) >> i) & 1) << i
        assert tick(row) == value
        value = row
    return value


def header(x, y):
    """The launch uses sites 175 and 177. Every other site is independent."""
    w = (carrier(95) >> (4750-3448)) & ((1 << 1451)-1)
    return (w & ~(5 << 863)) | (x << 863) | (y << 865)


@lru_cache(maxsize=None)
def seam(op):
    w, ticks = (header(0, 0), BOOT) if op is None else (strip(op), TIME[op])
    a = b = 0
    for t in range(ticks):
        a |= (w & 1) << t
        b |= ((w >> 1) & 1) << t
        w = tick(w)
    return a, b, (1 << ticks)-1


@lru_cache(maxsize=16)
def program(commands):
    material = bytearray()
    for op in reversed(commands):
        w = strip(op)
        current = bytearray((w >> i) & 1 for i in reversed(range(WIDTH[op])))
        material = current + inverse(material, *seam(op))
    left = inverse(material, *seam(None))
    return len(left), int('0' + ''.join(map(str, left)), 2)


def prepare(commands, x, y):
    if set(commands) - {'N', 'T'} or x not in (0, 1) or y not in (0, 1):
        raise ValueError('Expected N or T commands and binary inputs')
    n, left = program(commands)
    return 688+n, (header(x, y) << n) | left


def replay(commands, x, y):
    """All samples use ordinary Rule 30 updates on one finite initial row."""
    width, w = prepare(commands, x, y)
    t, j = BOOT, 0
    for _ in range(t):
        w = tick(w)
    for op in commands:
        index = width + j - t
        x = (w >> index) & 1
        y = (w >> (index+34)) & 1
        c = (w >> (index-29)) & 1
        for _ in range(TIME[op]):
            w = tick(w)
        index -= WIDTH[op]
        out = (w >> index) & 1
        carry = (w >> (index+34)) & 1
        yield t, j, c, x, y, out, carry
        t += TIME[op]
        j += TIME[op]-WIDTH[op]


def check():
    for commands in ('T', 'N', 'NNNNNN', 'TNTNNTTN', 'TNNNTT'):
        size, initial = prepare(commands, 0, 0)
        for x in (0, 1):
            for y in (0, 1):
                width, w = prepare(commands, x, y)
                assert size == width and w.bit_length() <= width+763
                assert (w ^ initial) == ((x << (width+175)) | (y << (width+177)))
                for op, event in zip(commands, replay(commands, x, y), strict=True):
                    t, j, c, a, b, u, v = event
                    assert (a, b, c) == (x, y, int(op == 'T'))
                    x, y = (x, 1-y) if c else (1-(x & y), x)
                    assert (u, v) == (x, y)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('commands', nargs='?', default='NNNNNN', help='N for NAND shift, T to toggle Y')
    parser.add_argument('--bits', default='11', choices=('00', '01', '10', '11'))
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        check()
        print('Input isolation, NAND shift and Y toggle passed')
    print(' tick    site  command  X Y   next X Y')
    for t, j, c, x, y, a, b in replay(args.commands, *map(int, args.bits)):
        print(f'{t:5d} {j:7d}      {"NT"[c]}   {x} {y}        {a} {b}')
