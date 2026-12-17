#!/usr/bin/env python3
"""Exact growing word and an indefinitely repeating physical reader on one row."""

from argparse import ArgumentParser

DRIVE = 500431
MASK = (1 << 19) - 1


def tick(row):
    return row ^ ((row >> 1) | (row >> 2))


def ground():
    out = []
    w = DRIVE
    for _ in range(3705):
        out.append(w)
        w = tick(w | (w << 19)) & MASK
    assert w == DRIVE
    return out


RING = ground()


def stock(n, i):
    w = RING[(n + i) % 3705]
    return 2 * ((w >> ((-2*i-1) % 19)) & 1) + ((w >> ((-2*i) % 19)) & 1)


def send(x, q):
    return ((-x) % 4, (x+1) % 4, 3-x, 3-x)[q]


def advance(n, word):
    """One pass with the proven bound, stopping as soon as the carry matches."""
    q = 0
    out = []
    size = 0
    for i in range(len(word) + 3706):
        x = word[i] if i < len(word) else stock(n, i)
        q = send(x, q)
        out.append(q)
        if q != stock(n+1, i):
            size = i + 1
        elif i + 1 >= len(word):
            return out[:size]
    raise AssertionError('No synchronizing carry in the proven window')


def words(count):
    w = [2]
    yield w
    for n in range(count):
        w = advance(n, w)
        yield w


def replay(count, suppress=False):
    """Read AXYT directly from four raw bits at every occurrence of the header."""
    row = DRIVE  # Moving coordinates -19 through -1, blank to the right.
    base = None
    for t in range(168 + 256*count + 1):
        if t < 9:
            assert (row ^ RING[t]) & 4 == 0
        if t == 9:
            assert (row ^ RING[t]) & 4
            if suppress:
                row ^= 4
        if row >> 4 == 0x7b97:
            if base is not None:
                assert t-base == 256
                trace[256] = f'{row & 15:04b}'
                yield base, trace
            base = t
            trace = {}
        if base is not None and t-base in (0,104,113,139,214,244):
            trace[t-base] = f'{row & 15:04b}'
        row = tick(row)


def check(count=128):
    seq = list(words(count))
    if count:
        assert seq[1] == list(map(int, '231333113'))
    depth = max(map(len, seq)) + 20
    width = (2*depth+18)//19 * 19
    raw = [DRIVE * ((1 << width)-1) // MASK]
    for _ in range(count+depth):
        raw.append(tick(raw[-1]))
    for n, w in enumerate(seq):
        assert not w or w[-1] != stock(n, len(w)-1)
        for i in range(depth):
            r = raw[n+i] >> (width-2*i-1)
            digit = 2*(r & 1)+((r >> 1) & 1)
            assert digit == (w[i] if i < len(w) else stock(n, i))
    for suppress in (False, True):
        events = list(replay(10, suppress))
        assert len(events) == 10
        for m, (t, ev) in enumerate(events):
            assert t == 168 + 256*m
            a, x, y, z = map(int, ev[0])
            u, v, w, d, e, q = (tuple(map(int, ev[t])) for t in (104,113,139,214,244,256))
            assert (a, x) == (m % 2, int(suppress))
            assert u == (1-a, x^(1-a), y^a, z^(y if a else x))
            assert v[1] == u[1]
            assert w[2:] == (v[2]^(1-v[1]), v[3]^v[1])
            assert e[:3] == (d[0], d[1]^(1-d[0]), d[2]^d[0])
            assert q[:3] == e[:3] == (1-a, x, y^a^x)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--passes', type=int, default=10)
    parser.add_argument('--rounds', type=int, default=4)
    parser.add_argument('--suppress', action='store_true', help='restore X at tick 9 in the reader diagnostic')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.passes < 0 or args.rounds < 0:
        parser.error('Counts must be nonnegative')
    if args.check:
        check()
        print('Verified 128 passes against raw Rule 30 and ten rounds in each copy.')
    print('pass  size  minimal word on the original row')
    for n, v in enumerate(words(args.passes)):
        print(f'{n:4} {len(v):5}  {"".join(map(str, v))}')
    print('AXYT on the', 'diagnostic copy' if args.suppress else 'original row')
    print('tick  init  +104  +113  +139  +214  +244  +256  change at +139')
    for t, e in replay(args.rounds, args.suppress):
        print(f'{t:4}', *(e[k] for k in (0,104,113,139,214,244,256)), 'YT'[int(e[113][1])], sep='  ')
