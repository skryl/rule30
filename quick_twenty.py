"""Replay a remote gate on the recurring twenty-tick Rule 30 processor.

Requires quick_jump.py in the same directory. Every orbit is computed
by advancing the whole detector cone with the ordinary local rule.
"""
import argparse
from quick_jump import PATCH, PERIOD, Q7, TABLE


def columns(length):
    c, d = 0x7ff7f, 0
    for _ in range(length):
        yield c
        c, d = ((c >> 1) | ((c & 1) << 19)) ^ (c | d), c


def west(t):
    return sum(((c >> t) & 1) << (14-j) for j, c in enumerate(columns(15)))


# In all patterns the low bit is site -14. A token also requires site 1 low.
PRIMARY, OPTIONAL = west(1), west(9)
LATCHES = {(west(t) | (p << 15), (1 << (15+n))-1): (t, p)
           for t, n, targets in [(4, 6, [15, 23, 55]), (5, 3, [6]), (7, 3, [0, 2])]
           for p in targets}


def latch(word):
    matches = [v for (bits, mask), v in LATCHES.items() if word & mask == bits]
    assert len(matches) <= 1
    return matches[0] if matches else None


def rail(distance, positive, count):
    """Site zero and enough sites to its left for the chosen horizon."""
    c, d = (0x3269, 0x3db09) if positive else (0x415d, 0x37e41)
    requests = [2 * int(j % 7 != 6) for j in range(distance)]
    requests += [2*((c >> j) & 1) + ((d >> j) & 1) for j in range(18)]
    size = (count+7)//8
    stock = [w & 1 for w in columns(8*size)]
    assert all(v == PERIOD[i % 155] for i, v in enumerate(stock[1679:]))
    y = bytearray(sum(stock[8*i+j] << j for j in range(8)) for i in range(size))
    for pair in reversed(requests):
        for i, v in enumerate(y):
            pair, y[i] = TABLE[pair][v]
    return int(''.join(f'{v:08b}'[::-1] for v in y), 2), len(y)*8-1


def advance(z):
    return z ^ ((z >> 1) | (z >> 2))


def bit(row, site):
    z, origin = row
    return (z >> (origin + site)) & 1


def view(row):
    z, origin = row
    return (z >> (origin-14)) & 0x1fffff


def nand(row):
    return 1-bit(row, 3)*bit(row, 4)


def gate(rows, offset):
    answer = nand(rows[offset+1])
    assert bit(rows[offset+7], 2) == answer
    assert bit(rows[offset+8], 1) == 1-answer
    assert bit(rows[offset+8], 2) == answer


def check_copy(rows, stage, v, also_next):
    z, origin = rows[stage]
    z ^= (bit(rows[stage], 2) ^ v) << (origin+2)
    sub = {}
    for t in range(stage, 42):
        sub[t] = z, origin
        z = advance(z)
        origin -= 1
    assert bit(sub[stage], 2) == v
    assert bit(sub[8], 1) == bit(sub[8], 2) == v
    next_result = nand(sub[21])
    if also_next:
        assert next_result == 1-v
    extras = [9]*v + [29]*next_result
    assert [t for t, y in sub.items() if view(y) & 65535 == OPTIONAL] == extras
    assert [t for t, y in sub.items() if view(y) & 65535 == PRIMARY] == [21, 41]
    if v:
        gate(sub, 8)
    if next_result:
        gate(sub, 28)


def check_run(z, origin, start, expected, passes):
    for t in range(start):
        small = view((z, origin))
        assert small & 65535 not in (PRIMARY, OPTIONAL)
        assert latch(small) is None
        z = advance(z)
        origin -= 1
    rows = []
    for j in range(20*passes+22):
        rows.append((z, origin))
        z = advance(z)
        origin -= 1
    outcomes = []
    for k in range(passes):
        cycle = rows[20*k:20*k+42]
        r = nand(cycle[1])
        outcomes.append(r)
        w = list(map(view, cycle[:20]))
        assert [i for i, x in enumerate(w) if x & 65535 == PRIMARY] == [1]
        assert [i for i, x in enumerate(w) if x & 65535 == OPTIONAL] == [9]*r
        stamps = [(i, latch(x)) for i, x in enumerate(w) if latch(x)]
        assert len(stamps) == 1
        stage, (t, p) = stamps[0]
        assert stage == t and ((p >> 1) & 1) == bit(cycle[t], 2) == r
        if k == 0:
            assert stage == 7
        assert bit(cycle[8], 1) == bit(cycle[8], 2) == r
        if r:
            gate(cycle, 8)
        for v in range(2):
            check_copy(cycle, stage, v, k == 0)
    assert outcomes[:2] == [expected, 1-expected]
    assert '00' not in ''.join(map(str, outcomes))
    return outcomes


def replay(n, suffix, passes):
    distance = 4242+70*n
    start = distance+18
    length = start+20*passes+37
    left = [rail(distance, s, length) for s in (False, True)]
    copies = (distance+38+14)//15
    tile = Q7 * ((1 << (15*copies))-1) // ((1 << 15)-1)
    tile = (tile & ((1 << (distance+38))-1)) | (suffix << (distance+38))
    pos = 915+15*n
    optional = 0
    print(f'Data sites {pos+19} and {pos+21}, first main tick {start+1}')
    for g in range(16):
        f = min(g, 15-g)
        west_bits, o = left[g == (15-f if f < 6 else f)]
        for j in range(4):
            a, b = j & 1, j >> 1
            patch = PATCH[f] ^ (a << 19) ^ (b << 21)
            z = west_bits | (((tile ^ (patch << pos)) >> 1) << (o+1))
            assert bit((z, o), pos+19) == a and bit((z, o), pos+21) == b
            expected = (g >> j) & 1
            outcomes = check_run(z, o, start, expected, passes)
            optional += sum(outcomes)
    print(f'Checked {64*passes} primary and {optional} optional NANDs, '
          f'{128*passes} single-site interventions')
    print(f'First optional tick {start+9} on a high answer, {start+29} on a low answer')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--block', type=int, default=0)
    parser.add_argument('--suffix', type=lambda s: int(s, 0), default=0)
    parser.add_argument('--passes', type=int, default=32)
    args = parser.parse_args()
    if min(args.block, args.suffix) < 0 or args.passes < 2:
        parser.error('use a nonnegative block and suffix, and at least two passes')
    replay(args.block, args.suffix, args.passes)
