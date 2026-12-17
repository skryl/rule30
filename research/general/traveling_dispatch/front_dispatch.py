#!/usr/bin/env python3
"""A traveling address writes one of the two options before it chooses."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.traveling_nand.front import tick
from research.general.traveling_nor.front_nor import carrier, inverse
from research.general.traveling_pair.front_pair import BOOT, header, seam

BLOCK = 1477
TICKS = 1170
RECORD = 2*BLOCK
STEP = 2*TICKS
DRIFT = RECORD-STEP
START = 2457+BLOCK


@lru_cache(maxsize=None)
def card(second, bit):
    """The reference signal and command, with the far left in bit zero."""
    raw = carrier() >> (4750-START)
    if not second:
        return raw ^ ((222205 | ((1-bit) << 12)) << (START-2475))
    rows = [raw]
    for _ in range(61):
        rows.append(tick(rows[-1]))
    value = rows[-1] ^ ((147798 | (bit << 15)) << (START-2547))
    for row in reversed(rows[:-1]):
        for i in range(START-2530, -1, -1):
            row ^= (((tick(row) ^ value) >> i) & 1) << i
        assert tick(row) == value
        value = row
    return value


@lru_cache(maxsize=None)
def boundary(second):
    w = card(second, 0)
    a = b = 0
    for t in range(TICKS):
        a |= (w & 1) << t
        b |= ((w >> 1) & 1) << t
        w = tick(w)
    return a, b, (1 << TICKS)-1


@lru_cache(maxsize=16)
def program(commands):
    material = bytearray()
    for op in reversed(commands):
        for second, bit in ((True, 1-(op >> 1)), (False, op & 1)):
            w = card(second, bit)
            current = bytearray((w >> i) & 1 for i in reversed(range(BLOCK)))
            material = current + inverse(material, *boundary(second))
    left = inverse(material, *seam(None))
    return len(left), int('0' + ''.join(map(str, left)), 2)


def prepare(commands, address):
    if address not in (0, 1) or any(o not in range(4) for o in commands):
        raise ValueError('Address must be a bit, commands are base-four digits')
    n, w = program(tuple(commands))
    return n+688, (header(1, address) << n) | w


def run(w, n):
    for _ in range(n):
        w = tick(w)
    return w


def replay(commands, address, edit=None):
    """Read ordinary cells. Optional (round, beta, gamma) edits one record only."""
    width, w = prepare(commands, address)
    w = run(w, BOOT)
    for i, op in enumerate(commands):
        t, x = BOOT+STEP*i, -DRIFT*i
        root = width+x-t
        pos = root-BLOCK
        a = (w >> (root+34)) & 1
        d = (w >> (root-7)) & 1
        w = run(w, TICKS)
        u = (w >> pos) & 1
        v = (w >> (pos+34)) & 1
        w = run(w, 60)
        raw = (w >> (pos-75)) & 7
        w = tick(w)
        if edit and i == edit[0]:
            w = (w & ~(3 << (pos-76))) | ((2*edit[1]+edit[2]) << (pos-76))
        beta = (w >> (pos-75)) & 1
        gamma = (w >> (pos-76)) & 1
        select = (w >> (pos-66)) & 1
        w = run(w, TICKS-61)
        value = (w >> (pos-BLOCK+34)) & 1
        yield t, x, a, d, u, v, raw, beta, gamma, select, value


def check():
    for word in [(0, 1, 2, 3), (1, 2, 1), (2, 3, 0, 1, 1)]:
        width, row = prepare(word, 0)
        assert prepare(word, 1) == (width, row ^ (1 << (width+177)))
        for s in range(2):
            for edit in [None] + [(i, b, g) for i in (0, 1) for b in range(2) for g in range(2)]:
                a = s
                for i, event in enumerate(replay(word, s, edit)):
                    t, x, addr, d, u, v, raw, b, g, select, out = event
                    assert addr == select == a and d == (word[i] & 1)
                    assert (u, v) == (a | (1-d), a | d)
                    assert raw == 4*v
                    assert (b, g) == (edit[1:] if edit and i == edit[0]
                                      else (a | d, 1-(word[i] >> 1)))
                    a = 1-g if select else b
                    assert out == a


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('word', nargs='?', default='111111')
    parser.add_argument('--address', type=int, default=0, choices=(0, 1))
    parser.add_argument('--edit', nargs=3, type=int, metavar=('ROUND', 'BETA', 'GAMMA'))
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        check()
        print('Address, writes, selected reads, and both-bit comparisons passed')
    print(' tick     X   addr d    X Y   raw   B G A   next')
    for t, x, a, d, u, v, raw, b, g, sel, out in replay(tuple(map(int, args.word)), args.address, args.edit):
        print(f'{t:5d} {x:5d}    {a}  {d}    {u} {v}   {raw:03b}   {b} {g} {sel}     {out}')
