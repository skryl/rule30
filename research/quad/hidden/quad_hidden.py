"""Build and replay the period-23 two-state records and their release gate.

All preparation, including the optional three-cell payload, is at tick
zero. The replay uses the raw light cone via orbits.sample. No steering
or cell replacement is performed during the run.
"""

from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row

WIDTH = 372
SITE = 328
TICK = 322

# Time zero is the low bit of each temporal column. These two finite
# paths were found by searching right-to-left in the period-46 graph.
# The path starts and ends at the same period-23 key, up to a time shift.
ROOT = tuple(v * ((1 << 23) + 1) for v in (0x155555, 0x1FFFFD))
ACTIVE = 0x193056A10C8FE0631AA33F79BAFAB26898373EF4076E00EE45A0E60B7E555
PAD = 0x18D5


def evolve(word: int, ticks: int) -> int:
    """Packed right-moving frame, used only for encoding and prediction."""
    for _ in range(ticks):
        word ^= word >> 1 | word >> 2
    return word


def prepend(a: int, drive: int, width: int, bit: int) -> tuple[int, int]:
    """New temporal key when the adjacent lower site starts with bit."""
    v = drive << 1
    shift = 1
    while shift < width:
        v ^= v << shift
        shift *= 2
    x = (~v if bit else v) & ((1 << width) - 1)
    return x, x | a


def columns(seed: int, width: int, shift: int) -> list[int]:
    """The two base paths on the 46-tick temporal graph."""
    a, drive = ROOT
    cols = []
    for j in range(width - 1, -1, -1):
        assert drive.bit_count() % 2 == 0
        a, drive = prepend(a, drive, 46, (seed >> j) & 1)
        cols.append(a)
    rotated = tuple((x >> shift | x << (46-shift)) & ((1 << 46)-1) for x in ROOT)
    assert (a, drive) == rotated
    return cols[::-1]


def records() -> tuple[str, str]:
    """Construct both spatial words from the two paths."""
    active = columns(ACTIVE, 242, 6)
    pad = columns(PAD, 13, 4)
    incoming = 19
    blocks = []
    # Traversal order is right to left. The net phase shift is 46.
    for tile, delta in [(pad, 4)] * 3 + [(active, 6)] + [(pad, 4)] * 7:
        blocks.append((tile, incoming))
        incoming = (incoming + delta) % 23
    assert incoming == 19
    words = [''.join(str(a >> (phase+half) & 1)
                     for tile, phase in reversed(blocks) for a in tile)
             for half in (0, 23)]
    low, high = sorted(words, key=lambda w: w[SITE])
    assert low[SITE] == '0' and high[SITE] == '1'
    assert low[:48] == high[:48] and low[0] == '0'
    return low, high


WORDS = records()


@lru_cache(None)
def preparation() -> tuple[str, str]:
    """Solve for zero on every negative ray at release.

    At each lower site choose the unique initial bit which cancels
    the parity of its drive over the first 322 ticks. Repeating a
    boundary key gives the exact infinite periodic left end.
    """
    word = int((WORDS[0] * 2)[::-1], 2)
    a = drive = 0
    for t in range(TICK):
        a |= (word & 1) << t
        drive |= bool(word & 3) << t
        word = evolve(word, 1)
    seen = {}
    bits = []
    while (a, drive) not in seen:
        seen[a, drive] = len(bits)
        bit = drive.bit_count() & 1
        bits.append(str(bit))
        a, drive = prepend(a, drive, TICK, bit)
    cut = seen[a, drive]
    return ''.join(bits[:cut][::-1]), ''.join(bits[cut:])


def bank(data: str) -> Row:
    if not data or set(data) - set('01'):
        raise ValueError('supply at least one binary record')
    return Row(''.join(WORDS[int(b)] for b in data), 0, WORDS[0][::-1], WORDS[0])


def seed(data: str, enable: int) -> Row:
    if enable not in (0, 1):
        raise ValueError('enable must be zero or one')
    prefix, left = preparation()
    section = bank(data).data + WORDS[0]
    section = section[:WIDTH] + str(enable) + section[WIDTH+1:]
    return Row(prefix + section, -len(prefix), left, WORDS[0])


def payload(delay: int, b: int, a: int, c: int) -> tuple[str, str]:
    """Program the two targets and mask independently of the stored bank."""
    if delay <= 0 or delay % 2 or any(bit not in (0, 1) for bit in (b, a, c)):
        raise ValueError('delay must be positive and even, payload bits binary')
    base = seed('0', 0)
    start = min(base.start, -2*delay-2)
    lower = list(cone(base, start, 0))
    left = cone(base, start-len(base.left), start)[::-1]
    for i, bit in enumerate((b, a, c)):
        j = -2*delay-i
        k = j-start
        window = (''.join(lower[k:]) + WORDS[0]*2)[:2*TICK+1]
        current = evolve(int(window[::-1], 2), TICK) & 1
        lower[k] = str(int(lower[k]) ^ current ^ bit)
    return ''.join(lower), left


def program(data: str, enable: int, delay: int, b: int, a: int, c: int) -> Row:
    x = seed(data, enable)
    lower, left = payload(delay, b, a, c)
    return Row(lower + x.data[-x.start:], -len(lower), left, x.right)


def replay(data: str, enable: int, delay: int, b: int, a: int, c: int,
           backend: str = 'auto') -> tuple[str, list[str]]:
    x = program(data, enable, delay, b, a, c)
    q = enable & int(data[0])
    j = -2*delay
    t = TICK + delay
    windows = [(TICK, TICK+j-2, 3), (TICK, TICK, 2),
               (TICK, TICK+SITE, 1), (TICK, TICK+WIDTH, 1),
               (t, t+j-2, 4), (t+1, t+j-1, 3), (t+2, t+j, 1)]
    method, samples = sample(x, windows, backend)
    z = b ^ q
    expected = [f'{c}{a}{b}', f'{q}1', data[0], str(enable),
                f'{c}{a}{z}1', f'{c ^ (a | z)}{1-a}{1-z}', str(c ^ (a == z))]
    if samples != expected:
        raise AssertionError((data, enable, delay, b, a, c, samples, expected))
    return method, samples


def single_distance(depth: int) -> int:
    """The nearest nonzero lower ray after 2^depth ticks from one 1."""
    t = 1 << depth
    width = 2*t
    z = evolve(1 << width, t) & ((1 << width)-1)
    return width + 1 - z.bit_length()


def single_table(i: int, k: int, backend: str = 'auto') -> tuple[int, str]:
    """Exercise the general control theorem on a small clock.

    This one-1 clock has period one on its right suffix. It does not
    have the hidden bank's much larger guaranteed return interval.
    """
    distance = single_distance(i+k)
    windows = [(t, t-distance, distance+1) for t in range(0, (1 << (i+k))+1, 1 << i)]
    _, base = sample(Row('1'), windows, backend)
    _, other = sample(Row('101101' + '0'*(distance-1) + '1', -distance-5),
                      windows, backend)
    if any(a[1:] != b[1:] or a[0] == b[0] for a, b in zip(base, other)):
        raise AssertionError('independent target or lower payload changed the controller')
    states = [r[1:] for r in base]
    if states[0] != states[-1] or len(set(states)) != 1 << k:
        raise AssertionError('invalid cycle of control states')
    flags = ''.join(str(int(a[0] != b[0])) for a, b in zip(base, base[1:]))
    if flags.count('1') % 2 != 1:
        raise AssertionError('even selector parity')
    return distance, flags


def check(backend: str = 'auto') -> None:
    count = 0
    for delay in (2, 12, 120, 1024):
        for d, u, b, a, c in product((0, 1), repeat=5):
            method, _ = replay(f'{d}101110', u, delay, b, a, c, backend)
            count += 1
    print(f'Passed {count} bank and payload runs using {method}.')
    for k in range(1, 10):
        distance, table = single_table(0, k, backend)
        print(f'One-1 clock, k={k}, distance={distance}, '
              f'{table.count("1")} toggles in {len(table)} steps.')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data', nargs='?', default='1101')
    parser.add_argument('--enable', type=int, default=1)
    parser.add_argument('--delay', type=int, default=12)
    parser.add_argument('--bits', default='101', help='first target, mask, second target')
    parser.add_argument('--backend', default='auto')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        check(args.backend)
        return
    if len(args.bits) != 3 or set(args.bits) - set('01'):
        parser.error('--bits requires three bits')
    method, parts = replay(args.data, args.enable, args.delay, *map(int, args.bits),
                           backend=args.backend)
    print(f'{method} at tick {TICK}, gate={parts[1][0]}, '
          f'stored={parts[2]}, enable={parts[3]}')
    for i, window in enumerate(parts[4:]):
        t = TICK + args.delay + i
        print(f'Tick {t}, sites starting at {t-2*args.delay-2}, {window}')


if __name__ == '__main__':
    main()
