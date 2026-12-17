#!/usr/bin/env python3
"""Replay a fixed scanner and check every tick of its stationary detector."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass.overview.compass import prepare, stock
from research.compass.feedback.compass_feedback import arm, inverse
from research.general.traveling_nand.front import tick

PERIOD = 2634
DETECTOR = 2648
ORIGIN = -2352
MARKER = prepare('', 1, 0)[1]


def restore(target, n, a, b):
    """Preimage from two prescribed incoming histories, low tick first."""
    mask = (1 << n)-1
    out = bytearray()
    for bit in target:
        v = a | b
        u = bit ^ (v.bit_count() & 1)
        out.append(u)
        k = 1
        while k < n:
            v ^= v << k
            k *= 2
        a, b = ((v << 1) ^ -u) & mask, a
    return out


def boot(future):
    """Translate a single site into one of the two Compass profiles."""
    bus = bytearray(map(int, '11110000'))
    bus.extend(stock(7-i, 57) for i in range(8, 938))
    bus.extend(inverse(future, 808, -930, 57))
    # The 49 pad positions extend the output window. None can affect it.
    bus.extend([0]*49)
    return arm(bus)


def branch(w):
    return bytearray([0, 1, 0]) + restore(boot(w), 5, 10, 21)


def sample(w):
    target = boot(w)
    assert not target[0]
    a = sum((stock(-658, t) ^ 1) << t for t in range(950)) | (1 << 952)
    b = sum(stock(-657, t) << t for t in range(950)) | (1 << 952)
    header = bytearray(stock(-1-i) for i in range(657))
    header.append(1-stock(-658))
    return header + restore(target[1:], 953, a, b)


def pack(bits):
    return int('0'+''.join(map(str, bits)), 2)


@lru_cache(maxsize=12)
def window(n):
    """Return n periods of the initial left tape, nearest cell first."""
    if n < 0:
        raise ValueError('Negative length')
    bits = b''
    for _ in range(n):
        extended = bytes(sample(branch(bits)))
        assert extended[:len(bits)] == bits
        bits = extended
    assert len(bits) == n*PERIOD
    return bits


@lru_cache(maxsize=1)
def control():
    """The same low 2634 rays enter every unedited cycle."""
    return pack(window(1))


def start(w):
    if w < 0:
        raise ValueError('Negative input word')
    return MARKER | (w << 202)


def evolve(x, n):
    for _ in range(n):
        x = tick(x)
    return x


@lru_cache(maxsize=1)
def phase():
    y = (pack(window(2)) | (MARKER << (2*PERIOD)))
    return (evolve(y, 953) >> (2*PERIOD+ORIGIN-953)) & ((1 << DETECTOR)-1)


def next_word(x, flip=False):
    """Whole-word recurrence. A diagnostic may change the single output."""
    y = evolve(control() | (x << PERIOD), 953)
    if flip:
        y ^= 1 << 1977
    return evolve(y, 1681), (y >> 1977) & 1


class Pass(NamedTuple):
    tick: int
    inputs: str
    computed: int
    stored: int
    zero: int
    report: bool


def replay(w, rounds=3, flips=()):
    """Use one finite window of the fixed initial row, through the last tick."""
    if rounds < 0 or any(i < 0 or i >= rounds for i in flips):
        raise ValueError('Check the round count and diagnostic index')
    left = window(rounds+1)
    width = len(left)
    word = start(w)
    x = pack(left) | (word << width)
    detect = phase() | (1 << DETECTOR)
    mask = (1 << (DETECTOR+1))-1
    events = []
    for i in range(rounds):
        base = width-PERIOD*i
        assert x >> base == word
        assert word & ((1 << 202)-1) == MARKER
        for t in range(PERIOD):
            j = base-t
            if t == 950:
                inputs = ''.join(str((x >> (j+u)) & 1) for u in range(297, 300))
                a, b, c = map(int, inputs)
                computed = 1-(a & (b | c))
                stored = computed ^ int(i in flips)
            if t == 952:
                assert (x >> (j+295)) & 7 == 1 + 4*(1-computed)
            if t == 953:
                assert (x >> (j+296)) & 1 == computed
                if i in flips:
                    x ^= 1 << (j+296)
            if t == 1791:
                zero = (x >> (j+150)) & 1
                assert zero == 1-stored
            if t == 1795:
                assert (x >> (j+148)) & 7 == 2+4*zero
            if t == 1796:
                assert (x >> (j+149)) & 1 == 1
            report = (x >> (j+ORIGIN)) & mask == detect
            assert report == (t == 953 and bool(stored))
            x = tick(x)
        word, check = next_word(word, i in flips)
        assert check == stored
        assert x >> (base-PERIOD) == word
        events.append(Pass(PERIOD*i+953, inputs, computed, stored, zero, bool(stored)))
    return events


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument('input', nargs='?', type=int, default=0)
    p.add_argument('--rounds', type=int, default=3)
    p.add_argument('--flip', nargs='*', type=int, default=[], metavar='PASS',
                   help='invert the measured cell on a diagnostic copy, counting from 0')
    args = p.parse_args()
    for event in replay(args.input, args.rounds, args.flip):
        print(event)
