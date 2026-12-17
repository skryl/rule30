#!/usr/bin/env python3
"""Opposite directions on a common periodic background, with delayed reads."""
from argparse import ArgumentParser
from functools import lru_cache

from research.general.traveling_nand.front import tick
from research.general.traveling_nor.front_nor import inverse

STOCK = 863665196630573900275863889223
PERIOD = 101
TICKS = 820
WIDTH = 940
DRIFT = WIDTH-TICKS
LEFT = 20123965 | (2 << 25)
RIGHT = 17


def stock(j, t=0):
    return (STOCK >> ((95+j+11*t) % PERIOD)) & 1


@lru_cache(maxsize=1)
def boundary():
    return (*(sum(stock(j, t) << t for t in range(TICKS)) for j in (-940, -939)),
            (1 << TICKS)-1)


BARE = bytes(stock(-1-d) for d in range(PERIOD))


def repeat(n):
    return (BARE * ((n+PERIOD-1)//PERIOD))[:n]


@lru_cache(maxsize=32)
def program(commands, reach=None):
    """Return the left material from site -1 outwards, before tick zero.

    With reach omitted the rest of the half-line agrees with the stock.
    A finite reach produces just the requested window of this same row.
    """
    if set(commands) - {'0', '1'}:
        raise ValueError('Expected binary commands')
    if reach is not None and reach < 0:
        raise ValueError('Negative reach')
    commands = commands.rstrip('0')
    if reach is not None:
        commands = commands[:(reach+WIDTH-1)//WIDTH]
    prefix = b''
    for i in reversed(range(len(commands))):
        card = bytes((stock(-1) ^ int(commands[i]),)) + repeat(WIDTH)[1:]
        # One inverse can lose a margin of 24 cells per tick. Everything
        # outside the resulting width is provably the same periodic stock.
        limit = len(prefix)+24*TICKS if prefix else 0
        if reach is not None:
            limit = min(limit, max(0, reach-WIDTH*(i+1)))
        target = prefix[:limit]+repeat(limit)[len(prefix):]
        prefix = card + inverse(target, *boundary())
        if reach is None:
            bg = repeat(len(prefix))
            cut = len(prefix)
            while cut and prefix[cut-1] == bg[cut-1]:
                cut -= 1
            prefix = prefix[:cut]
    if reach is not None:
        return (prefix+repeat(reach)[len(prefix):])[:reach]
    return prefix


def prepare(commands, count=0, reach=None):
    if count < 0:
        raise ValueError('Negative count')
    gap = 0 if not count else 202*count-5
    head = LEFT if not count else RIGHT
    core = sum(stock(i) << i for i in range(gap)) | (head << gap)
    material = program(commands, reach)
    value = int('0'+''.join(map(str, material)), 2)
    return len(material), value | (core << len(material))


def observe(commands, count=0, rounds=None):
    if rounds is None:
        rounds = len(commands)
    width, row = prepare(commands, count, WIDTH*(rounds+1))
    for i in range(rounds+1):
        pos = width-WIDTH*i
        changed = ((row >> pos) ^ stock_word(count))
        marker = (changed & -changed).bit_length()-1
        assert marker == (202*count-2 if count else 3), (i, count, marker)
        cmd = 1 - ((row >> (pos-1)) & 1)
        assert cmd == (int(commands[i]) if i < len(commands) else 0)
        bit = (row >> (pos+3)) & 1
        assert bit == (count == 0)
        yield i*TICKS, -i*DRIFT, count, bit, cmd, marker-i*DRIFT
        if i == rounds:
            break
        for _ in range(TICKS):
            row = tick(row)
        count = int(count == 0) if cmd else count+int(count > 0)


def stock_word(count):
    length = 202*count+101
    return sum(stock(j) << j for j in range(length))


def probe(commands, count, index, q):
    """Read three sites and their local output long after one command."""
    width, row = prepare(commands, count, WIDTH*(index+1))
    pos = width-WIDTH*index
    delay = 2020*q+670
    for _ in range(TICKS*index+delay):
        row = tick(row)
    j = pos-1
    bits = tuple((row >> (j+i)) & 1 for i in range(3))
    return bits, (tick(row) >> j) & 1


def check():
    for cmds in ('', '1', '101', '0001', '10110001'):
        for c in (0, 1, 3, 12):
            list(observe(cmds, c, len(cmds)+2))
    for q in range(4):
        for bit in (0, 1):
            for hi in (0, 1):
                for n in (0, 1):
                    c = 9*q+3+hi-n
                    test = probe('0'*n+str(bit)+'101', c, n, q)
                    assert test == ((bit, 0, hi), bit ^ hi)
    for cmds in ('1', '111', '1001'):
        full = program(cmds)
        assert len(full) <= 20620*len(cmds)
        for n in (10, WIDTH*4, len(full)+11):
            expected = (full + repeat(n)[len(full):])[:n]
            assert program(cmds, n) == expected


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('word', nargs='?', default='1001')
    parser.add_argument('--count', type=int, default=0)
    parser.add_argument('--rounds', type=int)
    parser.add_argument('--probe', type=int, nargs=2, metavar=('INDEX', 'Q'))
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        check()
        print('Markers, command bits, late responses and stock tails passed')
    print(' tick    base    count    zero?   switch    marker')
    for event in observe(args.word, args.count, args.rounds):
        print(''.join(f'{item:8d}' for item in event))
    if args.probe:
        print('Late read and output', probe(args.word, args.count, *args.probe))
