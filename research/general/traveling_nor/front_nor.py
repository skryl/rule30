#!/usr/bin/env python3
"""Prepare and replay the traveling NOR chain with exact Rule 30 updates."""
from argparse import ArgumentParser
from functools import lru_cache

from research.general.traveling_nand.front import seed, stock, tick

OR_BITS = (313261, 51117)
ANCHOR = 4750
SHIFT = 2468
PERIOD = 1950
EDGE = -2456


@lru_cache(maxsize=None)
def carrier(phase=2, extra=0, lag=0):
    """The traveling reference at a phase of its 390-tick cycle."""
    extent = 6080
    w = stock(extent)
    for _ in range(1950 + phase):
        w = tick(w)
    return w >> (extent - ANCHOR - extra - lag)


def or_word(b, lag=0):
    return carrier(lag=lag) ^ (OR_BITS[b] << (ANCHOR - 2476))


@lru_cache(maxsize=None)
def not_word(lag=0):
    """Prepare the NOT contact 209 ticks in advance on the known strip."""
    width = ANCHOR + 486
    rows = [carrier(extra=486, lag=lag)]
    for _ in range(209):
        rows.append(tick(rows[-1]))
    # Site -2713 is the first bit of the approaching signal at this phase.
    value = rows[-1] ^ (3054 << (width - 2713 - 11))
    for row in reversed(rows[:-1]):
        # The bit to reconstruct enters by XOR. Work from right to left.
        for i in range(width - 2713, width - 3934 - 1, -1):
            row ^= (((tick(row) ^ value) >> i) & 1) << i
        assert (tick(row) ^ value) >> (width - 3934) == 0
        value = row
    return value


@lru_cache(maxsize=None)
def boundary(invert):
    """Two incident timelines, common to both incoming states."""
    row, ticks = (not_word(), 1170) if invert else (carrier(), 780)
    a = b = 0
    for t in range(ticks):
        a |= ((row >> 1302) & 1) << t
        b |= ((row >> 1303) & 1) << t
        row = tick(row)
    return a, b, (1 << ticks) - 1


def inverse(suffix, a, b, mask):
    """Preimage of the desired strip, given the timelines at its right."""
    out = bytearray()
    for target in suffix:
        # If v holds the per-tick toggles, final = initial XOR parity(v).
        v = a | b
        first = target ^ (v.bit_count() & 1)
        out.append(first)
        # Parallel prefix XOR reconstructs the entire incoming timeline.
        n = 1
        while n <= 1024:
            v ^= v << n
            n <<= 1
        a, b = ((v << 1) ^ -first) & mask, a
    return out


def prepend(command, suffix):
    """Encode one command. Lists run from the active end toward the left."""
    invert = command is None
    size, word = (1477, not_word()) if invert else (991, or_word(command))
    out = bytearray((word >> (1302+i)) & 1 for i in reversed(range(size)))
    return out + inverse(suffix, *boundary(invert))


@lru_cache(maxsize=None)
def launch_boundary():
    """Boundary common to all four assignments of the NAND inputs."""
    row = seed(ANCHOR, 'nand', 0, 0)[0]
    a = b = 0
    for t in range(1943):
        a |= ((row >> 2293) & 1) << t
        b |= ((row >> 2294) & 1) << t
        row = tick(row)
    return a, b, (1 << 1943) - 1


@lru_cache(maxsize=16)
def material_bits(payload, launch):
    material = bytearray()
    for b in reversed(payload):
        material = prepend(int(b), prepend(None, material))
    if launch:
        material = inverse(material, *launch_boundary())
    assert len(material) == SHIFT*len(payload)
    return int(''.join(map(str, material)), 2)


def prepare(payload, x, y=None):
    """Seed with an initial state x, or the NAND of two raw cells x and y."""
    if not payload or set(payload) - {'0', '1'} or x not in (0, 1) or y not in (None, 0, 1):
        raise ValueError('Expected a nonempty binary payload and binary input')
    length = SHIFT*len(payload)
    header = carrier(lag=19*(1-x)) if y is None else seed(ANCHOR, 'nand', x, y)[0]
    header >>= ANCHOR-2457
    return 2457+length, (header << length) | material_bits(payload, y is not None)


def replay(payload, x, y=None):
    """Emit literal samples. All cells are computed by Rule 30 alone."""
    width, row = prepare(payload, x, y)
    start = 0 if y is None else 1943
    for _ in range(start):
        row = tick(row)
    for n in range(len(payload)):
        time, site = start+PERIOD*n, start+EDGE-518*n
        i = width + site - time
        state, incoming = (row >> i) & 1, (row >> (i-2)) & 1
        for _ in range(780):
            row = tick(row)
        middle = (row >> (i-991)) & 1
        for _ in range(1170):
            row = tick(row)
        output = (row >> (i-SHIFT)) & 1
        yield time, site, state, incoming, middle, output


def check():
    for payload in ('0', '1', '00101', '11100', '010101', '000000'):
        width, initial = prepare(payload, 0, 0)
        for x in (0, 1):
            for y in (None, 0, 1):
                value = x if y is None else 1 - (x & y)
                if y is not None:
                    _, changed = prepare(payload, x, y)
                    assert changed ^ initial == (x << (width-17)) | (y << (width-20))
                for n, (_, _, state, b, middle, out) in enumerate(replay(payload, x, y)):
                    assert state == value and b == int(payload[n])
                    assert middle == state | b
                    value = 1 - middle
                    assert out == value
    for y in (None, 1):
        for n in range(3):
            width, u = prepare('000', 1, y)
            _, v = prepare('0'*n + '1' + '0'*(2-n), 1, y)
            for _ in range(n*PERIOD + (0 if y is None else 1943)):
                u, v = tick(u), tick(v)
            # Check the entire retained half-line at the time of use.
            assert (u ^ v) == 1 << (width + EDGE - SHIFT*n - 2)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('payload', nargs='?', default='00101')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--initial', type=int, default=0, choices=(0, 1))
    mode.add_argument('--nand', choices=('00', '01', '10', '11'), help='two raw cells X and Y')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        check()
        print('NAND, NOR, intermediate OR, and payload localization passed')
    print(' tick   site    x    b   OR  NOR')
    x, y = (args.initial, None) if args.nand is None else map(int, args.nand)
    for record in replay(args.payload, x, y):
        print('%5d %6d %4d %4d %4d %4d' % record)


if __name__ == '__main__':
    main()
