#!/usr/bin/env python3
"""A moving Rule 30 front and two raw inputs. All measurements use one literal row."""

from argparse import ArgumentParser

DRIVE = 500431
MASK = (1 << 19) - 1


def tick(w):
    return w ^ ((w >> 1) | (w >> 2))


def rotate(w):
    return tick(w | (w << 19)) & MASK


def stock(width):
    """Bits of the original row at positions -width through -1, left first."""
    assert width % 19 == 0
    return DRIVE * ((1 << width)-1) // MASK


def seed(width, gate, x, y):
    w, g = stock(width), DRIVE
    for _ in range(9):
        w, g = tick(w), rotate(g)
    for j, b in ((-17, x), (-18, y if gate == 'imp' else 0), (-20, y if gate == 'nand' else 0)):
        w = (w & ~(1 << (width+j))) | (b << (width+j))
    return w, g


def replay(gate, x, y, count):
    """Only the integer Rule 30 row is evolved. The reference is a separate ring."""
    end = 1990 + 390*(count-1)
    width = ((2*end+20+18)//19)*19
    w, g = seed(width, gate, x, y)
    scale = ((1 << width)-1) // MASK
    target = 2454
    visits = []
    hits = []
    edge = []
    record = physical = 0
    for t in range(end+1):
        d = w ^ (g * scale)
        depth = width - (d & -d).bit_length()+1 if d else 0
        edge.append(depth)
        if t >= 2331:
            assert depth == edge[t-390]+486
        if t >= 1941 and (t-1941) % 390 == 0:
            actual = (w >> (width-target)) & 1
            background = (g >> ((-target) % 19)) & 1
            assert record < target and background == 0
            assert depth == target-19*(1-actual)
            hits.append((t, t-target, actual, t-depth))
            target += 486
        if t >= 1990 and (t-1990) % 390 == 0:
            p = -522-96*((t-1990)//390)
            assert physical < -p and (g >> ((p-t) % 19)) & 1 == 0
            assert (w >> (width+p-t)) & 1 == hits[-1][2]
        record = max(record, depth)
        physical = max(physical, depth-t)
        header = (w >> (width-15)) == 0x7b97
        if header:
            assert t == 159+256*len(visits)
            visits.append({})
        if visits:
            h = t - 159 - 256*(len(visits)-1)
            if h in (0,104,113,139,214,244):
                visits[-1][h] = f'{(w >> (width-19)) & 15:04b}'
        w, g = tick(w), rotate(g)
    return hits, visits, edge


def check():
    for gate in ('nand', 'imp'):
        for x in (0, 1):
            for y in (0, 1):
                value = 1-(x & y) if gate == 'nand' else x | (1-y)
                hits, visits, edge = replay(gate, x, y, 9)
                assert len(hits) == 9
                for n, (t, p, a, left) in enumerate(hits):
                    assert (t, p, a) == (1941+390*n, -513-96*n, value)
                    assert left == p+19*(1-value)
                assert len(visits) >= 19
                for k, v in enumerate(visits):
                    a, lo, hi, out = map(int, v[0])
                    assert (a, lo) == (k % 2, 1-x)
                    if k == 0:
                        z = y if gate == 'imp' else 0
                        assert (hi, out) == (1-z, x & z)
                    if 104 in v:
                        assert tuple(map(int, v[104])) == (1-a, lo^(1-a), hi^a, out^(hi if a else lo))
                    if 139 in v:
                        pre, post = v[113], v[139]
                        assert int(pre[1]) == (x ^ a)
                        assert (int(pre[2]) ^ int(post[2])) == (1-(x ^ a))
                        assert (int(pre[3]) ^ int(post[3])) == (x ^ a)
                    if k+1 < len(visits):
                        assert visits[k+1][0][:3] == v[244][:3]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('bits', nargs='?', default='11', choices=('00', '01', '10', '11'), help='X then Y')
    parser.add_argument('--gate', default='nand', choices=('nand', 'imp'), help='NAND or Y implies X')
    parser.add_argument('--copies', type=int, default=4)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.copies < 1:
        parser.error('Use a positive number of copies.')
    if args.check:
        check()
        print('Verified all eight inputs, nine fresh cells and the simultaneous bank writes.')
    x, y = map(int, args.bits)
    hits, visits, edge = replay(args.gate, x, y, args.copies)
    print('tick    site   bit   leftmost difference')
    for t, p, b, left in hits:
        print(f'{t:4}  {p:6}    {b}   {left:6}')
    print('Stationary arrivals')
    for n, (_, _, b, _) in enumerate(hits):
        print(f'{1990+390*n:4}  {-522-96*n:6}    {b}')
    print('tick    AXYT   +104  +113  +139  +214  +244')
    for k, v in enumerate(visits[:4]):
        print(f'{159+256*k:4}   ', *(v[h] for h in (0,104,113,139,214,244)), sep='  ')
