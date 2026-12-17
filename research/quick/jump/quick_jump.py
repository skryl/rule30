"""Replay the two-input remote gate and its receiver directly in Rule 30.

All positions increase to the right. Input and patch words have their
lowest bit at their leftmost site. The suffix begins at site 4268+70n.
"""
import argparse


PATCH = (0x120d15, 0x13d0f7, 0x511a78, 0x527d37,
         0x42cf22, 0x5212ea, 0x177d37, 0x01b178)
Q8 = (127, 192, 159, 16, 151, 92, 241, 5, 119, 204, 153, 17, 17, 153, 85)
Q7 = 0x2887
CLEAR = (1 << 39) - 1


def column(i):
    return Q8[i if i < 8 else 8 + (i-8) % 7]


def trace():
    """One spatial period of the eventual ten-tick processor at phase zero."""
    c, d = 511, 341
    y = []
    for i in range(155):
        y.append(c & 1)
        c, d = ((c >> 1) | ((c & 1) << 9)) ^ (c | d), c
    assert (c, d) == (511, 341)
    return y


def inverse_byte(pair, z):
    """Recover eight bits at the preceding tick given two boundary bits."""
    a, b = pair >> 1, pair & 1
    y = 0
    for i in range(8):
        y |= a << i
        a, b = ((z >> i) & 1) ^ (a | b), a
    return 2*a + b, y


TABLE = [[inverse_byte(p, v) for v in range(256)] for p in range(4)]
PERIOD = trace()
WEST = sum(((column(i) >> 1) & 1) << (30-i) for i in range(31))
TAG = (WEST | (28 << 31), WEST | (120 << 31))


def rail(D, positive, count):
    """Only the needed sites of the rail, ordered from site 0 to the left."""
    c, d = (0xc30, 0xfff) if positive else (0xc14, 0xfd7)
    commands = [2 * int(i % 7 != 6) for i in range(D)]
    commands += [2 * ((c >> i) & 1) + ((d >> i) & 1) for i in range(12)]
    commands += [2 * int(i % 8 != 3) for i in range(36)]
    count = (count+7) // 8
    y = bytearray(sum(PERIOD[(8*i+j) % 155] << j for j in range(8))
                  for i in range(count))
    for pair in reversed(commands):
        for i, v in enumerate(y):
            pair, y[i] = TABLE[pair][v]
    # Bit 0 of y is site 0. In the replay site 0 is the highest rail bit.
    return int(''.join(f'{v:08b}'[::-1] for v in y), 2), 8*count-1


def simulate(z, origin, D, passes):
    """One ordinary Rule 30 orbit with the whole past light cone present."""
    marks, region = [], {}
    for t in range(D+48+10*passes+9):
        word = (z >> (origin-30)) & CLEAR
        if word in TAG:
            marks.append((t, TAG.index(word)))
        if t >= D+17:
            region[t-D-17] = (z, origin)
        z ^= (z >> 1) | (z >> 2)
        origin -= 1
    return marks, region


def check_latch(z, origin, b):
    """Times here are relative to report+3. A clocked word spans -6..1."""
    gap = 8 if b else 16
    marks = []
    for t in range(22):
        if (z >> (origin-6)) & 255 == 0x54:
            marks.append(t)
        if t == 4:
            assert (z >> (origin+1)) & 3 == 3*b
        if t == gap-3:
            assert (z >> (origin+3)) & 3 == 3*b
        if t == gap+4:
            assert (z >> (origin+1)) & 3 == 3*(1-b)
        z ^= (z >> 1) | (z >> 2)
        origin -= 1
    assert marks == [gap-3, 21]


def check_gates(region, answer, passes):
    def bit(t, x):
        z, origin = region[t]
        return (z >> (origin+x)) & 1

    assert bit(0, 3) == 1-answer and bit(0, 4) == 1
    assert bit(3, 2) == answer
    z, o = region[3]
    for v in range(2):
        check_latch(z ^ ((v ^ answer) << (o+2)), o, v)
    for k in range(1, passes+1):
        t = 31 + 10*k
        r = 1 - bit(t+1, 3) * bit(t+1, 4)
        assert bit(t+7, 2) == bit(t+8, 2) == r
        assert bit(t+8, 1) == 1-r


def replay(n, suffix, passes):
    D = 4242+70*n
    extent = D+48+10*passes+8+30
    yz = [rail(D, p, extent+1) for p in (False, True)]
    copies = (D+26+14) // 15
    tile = Q7 * ((1 << (15*copies))-1) // ((1 << 15)-1)
    tile = (tile & ((1 << (D+26))-1)) | (suffix << (D+26))
    origin = 915+15*n
    print(f'Data sites {origin+19} and {origin+21}, report tick {D+17}')
    for g in range(16):
        f = min(g, 15-g)
        positive = g == (15-f if f < 6 else f)
        left, o = yz[positive]
        for j in range(4):
            a, b = j & 1, j >> 1
            patch = PATCH[f] ^ (a << 19) ^ (b << 21)
            row = left | (((tile ^ (patch << origin)) >> 1) << (o+1))
            assert (row >> (o+origin+19)) & 1 == a
            assert (row >> (o+origin+21)) & 1 == b
            answer = (g >> j) & 1
            hits, region = simulate(row, o, D, passes)
            assert hits == [(D+17, answer)], (g, j, hits)
            check_gates(region, answer, passes)
    print(f'Checked all 64 runs, 128 latch choices and {passes} later NANDs per run')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--block', type=int, default=0)
    ap.add_argument('--suffix', type=lambda s: int(s, 0), default=0)
    ap.add_argument('--passes', type=int, default=30)
    args = ap.parse_args()
    if min(args.block, args.suffix, args.passes) < 0:
        ap.error('arguments must be nonnegative')
    replay(args.block, args.suffix, args.passes)
