"""Regenerate the finite certificates of the 54-tick autonomous sampler."""
from research import REPO_ROOT
from pathlib import Path
from research.quick.lifetime.quick_lifetime_boxes import box, pack

C, Q = 0x2ffadff5bff09d, 0x10002000e02
KEYS = [
    {680, 2728, 4776, 6824, 8872, 10920, 13992, 15016, 17064, 19112, 21160,
     24232, 26280, 27304, 31400, 33448, 35496, 37544, 39592, 41640, 43688,
     47784, 49832, 51880, 53928, 55976, 57000, 58024, 59048, 60072, 64168, 65192},
    {2536, 4584, 12776, 20968, 31208, 35304, 37352, 45544, 47592, 51688, 53736, 61928, 63976}]


def tick(x, t):
    c = C >> t & 1
    assert c or (x & 1) == (Q >> t & 1)
    return ((2*x+c) ^ (x | (x >> 1))) & 65535


def trace(S, lo, hi):
    result = [S]
    for t in range(lo, hi):
        result.append({tick(x+(b << 16), t) for x in result[-1] for b in (0, 1)})
    return result


def links(S, t, T):
    words = sorted(T)
    return pack(7, (words.index(tick(x+(b << 16), t)) for x in sorted(S) for b in (0, 1)))


def edits(S, v, T):
    words = sorted(T)
    return pack(7, (words.index((x & ~64) | (v << 6)) for x in sorted(S)))


def force(S, v):
    return {(x & ~64) | (v << 6) for x in S}


def tables():
    a = [trace(S, 0, 24) for S in KEYS]
    end = a[0][-1] | a[1][-1]
    b = [trace(force(end, i), 24, 54) for i in (0, 1)]
    for i in (0, 1):
        assert b[i][-1] <= KEYS[i]
        b[i][-1] = KEYS[i]
    return a, b


def validate():
    directory = REPO_ROOT / 'Rule30'
    first, second = tables()
    for name, offset, table in [('Front', 0, first), ('Rear', 24, second)]:
        lean = (directory / f'QuickLifetimeSample{name}.lean').read_text()
        for v in (0, 1):
            states = table[v]
            for t, S in enumerate(states[:-1]):
                assert box(S) in lean
                assert links(S, offset+t, states[t+1]) in lean
            if name == 'Front':
                assert box(states[-1]) in lean
            else:
                for k in (0, 1):
                    assert edits(first[k][-1], v, states[0]) in lean


def rail(length):
    c, q = C, Q
    y = 0
    for _ in range(length):
        y = 2*y + ((c >> 24) & 1)
        c, q = ((c >> 1) | ((c & 1) << 53)) ^ (c | q), c
    return y


def roll(z):
    return z ^ ((z >> 1) | (z >> 2))


def test(p, q, r, high, loops, west, width):
    x = 0xf3b42f1a8 | (p << 6) | (q << 11) | (r << 30) | (high << 113)
    z = west | (x << width)
    i = width-1
    assert [(z >> (i+j)) & 1 for j in (7, 12, 31)] == [p, q, r]
    pulses = []
    counts = [0]*4
    v = p
    for t in range(30+54*loops):
        view = (z >> i) & 2047
        if view >> 1 & 255 == 234:
            pulses.append(t)
        if t == 54:
            for b in (0, 1):
                copy = z ^ (((view >> 7 & 1) ^ b) << (i+7))
                for j in range(55):
                    if j == 30:
                        assert (copy >> (i-j+7)) & 1 == b
                    if j == 49:
                        assert (copy >> (i-j+10)) & 1 == r
                    if j == 54:
                        assert (copy >> (i-j+7)) & 1 == 1-(b | r)
                    copy = roll(copy)
        if t == 29:
            assert pulses == [28 if p else 13]
            pulses = []
        if t >= 30:
            k, d = divmod(t-30, 54)
            if d == 0:
                assert view >> 7 & 1 == view >> 9 & 1 == v
            if d == 19:
                b = view >> 10 & 1
                if k < 2:
                    assert b == (q, r)[k]
                counts[2*v+b] += 1
                answer = 1-(v | b)
                for w in (0, 1):
                    copy = z ^ ((b ^ w) << (i+10))
                    for j in range(1, 6):
                        copy = roll(copy)
                        if j in (3, 5):
                            assert (copy >> (i-j+7)) & 1 == 1-(v | w)
            if d in (22, 24):
                assert (view >> 7) & 1 == answer
            if d == 53:
                assert [j-30-54*k for j in pulses] == ([22, 52] if answer else [37])
                pulses = []
                v = answer
        z = roll(z)
        i -= 1
    return counts


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--loops', type=int, default=64)
    parser.add_argument('--suffix', type=lambda s: int(s, 0), default=1)
    args = parser.parse_args()
    if args.loops < 2 or args.suffix < 0:
        parser.error('use at least two loops and a nonnegative suffix')
    validate()
    width = 30+54*args.loops+10
    west = rail(width)
    counts = [0]*4
    for n in range(8):
        v = test(n & 1, n >> 1 & 1, n >> 2, args.suffix, args.loops, west, width)
        counts = [i+j for i, j in zip(counts, v)]
    print('All three-input assignments and both first-answer replacements passed.')
    print('Counts by NOR input 00, 01, 10, 11', counts)
    print('Passes', sum(counts), 'detector pulses in those passes', sum(counts)+counts[0])


if __name__ == '__main__':
    main()
