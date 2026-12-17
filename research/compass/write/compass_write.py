#!/usr/bin/env python3
"""Replay stationary writes and a later read, with no edits after tick zero."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass.overview.compass import stock
from research.compass.scanner.compass_scanner import MARKER, PERIOD, boot, branch, control, evolve, pack, phase, restore, start
from research.general.traveling_nand.front import tick

ORIGIN = -1681
WIDTH = 1978
TABLE = (38, 15, 28, 31, 68, 39, 3, 17, 78, 4, 19, 8, 30, 0, 9, 7)


def flags(command):
    if command not in ('0', '1', 'S', 'I'):
        raise ValueError('Choose 0, 1, S or I')
    return int(command in '01'), int(command in '1I')


@lru_cache(maxsize=4)
def columns(command):
    replace, datum = flags(command)
    b = [stock(-656, t) ^ replace for t in range(950)] + [replace, 1-replace, replace]
    c = [stock(-655, t) for t in range(950)] + [0, 1]
    a = [1-datum]
    for t in range(952):
        a.append(a[-1] ^ (b[t] | c[t]))
    assert a[952] == 1-datum
    return pack(reversed(a)), pack(reversed(b))


def command_block(command, later):
    replace, datum = flags(command)
    head = bytearray(stock(-1-i) for i in range(655))
    head.extend([1-replace, 1-datum])
    return head + restore(boot(branch(later)), 953, *columns(command))


def finish(n, width):
    """The translated final count keeps the detector silent indefinitely."""
    offset = -240-(26340*n-240) % 101
    return bytes(stock(j) if j < 0 else (MARKER >> j) & 1
                 for j in range(-1-offset, -1-offset-width, -1))


@lru_cache(maxsize=8)
def prepare(program, full=False):
    """Left tape in order from site -1 outwards.

    With full=True this is the complete defect against the original
    stock at its original phase. Otherwise it is a crop of the same
    tape, covering the program and one additional period.
    """
    n = len(program)
    width = 340+24*PERIOD*n if full else PERIOD
    left = bytearray(finish(n, width))
    for command in reversed(program):
        left = command_block(command, left)
    assert len(left) == width + PERIOD*n
    if full:
        while left and left[-1] == stock(-len(left)):
            left.pop()
    return bytes(left)


def seed(w, program, full=False):
    left = prepare(program, full)
    return len(left), pack(left) | (start(w) << len(left))


def write(s, command):
    """Verified recurrence on the whole current right word."""
    replace, datum = flags(command)
    row = evolve(control() | (s << PERIOD), 953)
    h = (row >> 1977) & 1
    answer = datum if replace else h ^ datum
    row ^= ((h ^ answer) << 1977) | (replace << 1978)
    return evolve(row, 1681), h, answer


class Pass(NamedTuple):
    tick: int
    command: str
    read: int
    stored: int
    zero: int
    report: bool


def replay(w, program, full=False):
    """Check the physical row, continuation and detector, including one silent period."""
    left = prepare(program, full)
    reach = PERIOD*(len(program)+2)
    if full and len(left) < reach:
        left += bytes(stock(-1-i) for i in range(len(left), reach))
    width = len(left)
    word = start(w)
    x = pack(left) | (word << width)
    detector = (phase() >> 671) | (1 << (WIDTH-1))
    mask = (1 << WIDTH)-1
    events = []
    for i, command in enumerate(program):
        replace, datum = flags(command)
        base = width-PERIOD*i
        assert x >> base == word
        assert word & ((1 << 202)-1) == MARKER
        assert (x >> (base-656)) & 1 == 1-replace
        assert (x >> (base-657)) & 1 == 1-datum
        for t in range(PERIOD):
            j = base-t
            if t == 950:
                a, b, c = ((x >> (j+u)) & 1 for u in range(297, 300))
                h = 1-(a & (b | c))
                stored = datum if replace else h ^ datum
            if t == 952:
                assert (x >> (j+295)) & 7 == (1-datum) + 2*replace + 4*(1-h)
            if t == 953:
                assert (x >> (j+296)) & 1 == stored
            if t == 1791:
                zero = (x >> (j+150)) & 1
                assert zero == 1-stored
            if t == 1796:
                assert (x >> (j+149)) & 1 == 1
            assert ((x >> (j+ORIGIN)) & mask == detector) == (t == 953 and bool(stored))
            x = tick(x)
        word, computed, check = write(word, command)
        assert (computed, check) == (h, stored)
        assert x >> (base-PERIOD) == word
        events.append(Pass(i*PERIOD+953, command, h, stored, zero, bool(stored)))
    final = width-PERIOD*len(program)
    assert x & ((1 << final)-1) == pack(finish(len(program), final))
    for t in range(min(PERIOD, final+ORIGIN+1)):
        assert (x >> (final-t+ORIGIN)) & mask != detector
        x = tick(x)
    return events


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('program', nargs='?', default='11S')
    parser.add_argument('--word', type=int, default=17)
    parser.add_argument('--full', action='store_true',
                        help='use the whole finite patch with the original period-101 exterior')
    args = parser.parse_args()
    for event in replay(args.word, args.program.upper(), args.full):
        print(event)
