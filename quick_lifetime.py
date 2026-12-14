"""Replay the late-arriving memory and the event-driven NAND accumulator.

Run with quick_jump.py in the same directory. The bit at the low end
of a word is its leftmost cell. The checks evolve the physical detector
cone directly, including repeated single-site command writes.
"""
import argparse
from quick_jump import PATCH, Q7, TABLE


def columns(size):
    c, d = 11775, 4096
    for _ in range(size):
        yield (c >> 11) & 1
        c, d = ((c >> 1) | ((c & 1) << 14)) ^ (c | d), c


def rail(distance, positive, length):
    c, d = (0xbfe1b0, 0x3cdf) if positive else (0xbf5400, 0x247ff)
    pairs = [2 * int(i % 7 != 6) for i in range(distance)]
    pairs.extend(2*((c >> i) & 1) + ((d >> i) & 1) for i in range(24))
    size = (length+7)//8
    bits = list(columns(8*size))
    y = bytearray(sum(bits[8*i+j] << j for j in range(8)) for i in range(size))
    for p in reversed(pairs):
        for i, v in enumerate(y):
            p, y[i] = TABLE[p][v]
    return int(''.join(f'{v:08b}'[::-1] for v in y), 2), 8*size-1


def step(state):
    z, i = state
    return z ^ ((z >> 1) | (z >> 2)), i-1


def view(state):
    z, i = state
    assert i >= 0
    return (z >> (i+1)) & 511


def write(state, site, value):
    z, i = state
    mask = 1 << (i+site)
    return (z | mask if value else z & ~mask), i


def cue(state):
    return view(state) & 255 in (45, 234)


def lamp(state):
    return view(state) & 127 == 106


def next_report(state):
    for gap in range(1, 28):
        state = step(state)
        if cue(state):
            return gap, state
    raise AssertionError('missing report')


def epoch(state, v):
    for j in range(15):
        w = view(state)
        assert (w & 7 == 0) == (j == 0)
        assert (w >> 4 & 15 == 2) == (j == (1 if v else 14))
        assert lamp(state) == (j == (5 if v else 13))
        assert cue(state) == (j == (1 if v else 13))
        if j == 1 or cue(state) or lamp(state):
            assert w >> 7 & 1 == 1-v
        state = step(state)
    assert view(state) >> 6 & 1 == view(state) >> 8 == 1-v
    return state


def replay(n, suffix, passes):
    distance = 4242+70*n
    start = distance+24
    length = start+27*passes+30
    left = [rail(distance, s, length) for s in (False, True)]
    copies = (distance+38+14)//15
    tile = Q7 * ((1 << (15*copies))-1) // ((1 << 15)-1)
    tile = (tile & ((1 << (distance+38))-1)) | (suffix << (distance+38))
    pos = 915+15*n
    counts = {3: 0, 12: 0, 15: 0, 27: 0}
    for g in range(16):
        f = min(g, 15-g)
        west, i = left[g == (15-f if f < 6 else f)]
        for j in range(4):
            a, b = j & 1, j >> 1
            patch = PATCH[f] ^ (a << 19) ^ (b << 21)
            z = west | (((tile ^ (patch << pos)) >> 1) << (i+1))
            assert (z >> (i+pos+19)) & 1 == a and (z >> (i+pos+21)) & 1 == b
            state = z, i
            for _ in range(start):
                assert not cue(state) and not lamp(state)
                state = step(state)
            v = (g >> j) & 1
            free = state
            for k in range(passes):
                x = v ^ (k & 1)
                assert view(free) >> 6 & 1 == view(free) >> 8 == x
                epoch(write(free, 7, 1-x), 1-x)
                free = epoch(free, x)
            for _ in range(1 if v else 13):
                assert not cue(state)
                state = step(state)
            assert ((view(state) >> 7) & 1) == 1-v
            for k in range(passes):
                assert cue(state)
                x = (view(state) >> 7) & 1
                outputs = []
                for b in (0, 1):
                    gap, nxt = next_report(write(state, 8, b))
                    assert gap == ((27, 12), (15, 3))[x][b]
                    assert (view(nxt) >> 7) & 1 == 1-x*b
                    counts[gap] += 1
                    outputs.append(nxt)
                # Exercise repeated writes. The next command sees the current bit.
                state = outputs[(k ^ x ^ j) & 1]
    print(f'Raw cells at {pos+19} and {pos+21}. First epoch at {start}.')
    print(f'Checked {64*passes} unedited epochs, {64*passes} site-7 interventions, '
          f'{128*passes} site-8 command edges.')
    print('Counts by next-cue delay', counts)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--block', type=int, default=0)
    parser.add_argument('--suffix', type=lambda s: int(s, 0), default=1)
    parser.add_argument('--passes', type=int, default=32)
    args = parser.parse_args()
    if min(args.block, args.suffix) < 0 or args.passes < 1:
        parser.error('use a nonnegative block and suffix and a positive pass count')
    replay(args.block, args.suffix, args.passes)
