#!/usr/bin/env python3
"""Replay two overlapping banks and detect their clocks in Rule 30."""

from argparse import ArgumentParser

DRIVER = 500431  # low site first, 1111001101000101111
RING = (1 << 19) - 1
MASK = (1 << 27) - 1


def orbit(word, ticks, flip=False):
    # The 8-bit patch sits at moving coordinates -4 through +3. Every
    # cell farther right continues the 19-bit period. The left tail is zero.
    if len(word) != 5 or set(word) - {'0', '1'}:
        raise ValueError('Enter mode, address, low, high and target as five bits.')
    x = int(word, 2) | (7 << 5) | (DRIVER << 8)
    for t in range(ticks + 1):
        yield t, x
        if flip == 'address' and t == 80:  # Only for the comparison, after sampling.
            x ^= 8
        if flip == 'low' and t == 4565:
            x ^= 4
        if flip == 'middle' and t == 1755:
            x ^= 16
        q = x | (((x >> 8) & 3) << 27)
        x = (q ^ ((q >> 1) | (q >> 2))) & MASK


def replay(word, count, flip=False):
    if count < 1:
        raise ValueError('Use a positive round count.')
    end = 4565 + 3705*(count-1)
    sent = {}
    before = None
    tx = rx = 0
    for t, x in orbit(word, end, flip):
        if (x >> 8) == DRIVER:
            tx = t+80
        if t == tx:
            sent[t] = (x >> 3) & 1
        if ((x >> 5) & RING) == DRIVER and t-4405 in sent:
            rx, before = t, format(x & 31, '05b')
        if t != rx+80 or before is None:
            continue
        after = format(x & 31, '05b')
        a, s, u, v, b = map(int, before)
        data = v if s else u
        assert s == sent[rx-4405] ^ int(flip == 'address' and rx == 4485)
        assert tuple(map(int, after)) == (a^1, s^a, u^(1-s), v^s, b^data)
        yield rx-4405, sent[rx-4405], rx, before, data, t, after


def route(word, count, flip=False):
    if count < 1:
        raise ValueError('Use a positive round count.')
    starts, writes, reads = {}, {}, {}
    end = 8270+3705*(count-1)
    for t, x in orbit(word, end, 'middle' if flip else False):
        if (x >> 6) & RING == DRIVER and t+6515 <= end:
            starts[t] = format((x >> 1) & 31, '05b')
        if t-80 in starts:
            writes[t] = format((x >> 1) & 31, '05b')
        if t-6435 in starts:
            assert (x >> 5) & RING == DRIVER
            reads[t] = format(x & 31, '05b')
        k = t-6515
        if k not in starts:
            continue
        p, u, v, w = starts[k], writes[k+80], reads[k+6435], format(x & 31, '05b')
        first = int(p[1]) ^ int(flip and k==1755)
        assert int(p[2]) ^ (1-first) == int(u[2])
        assert int(p[3]) ^ first == int(u[3])
        second = int(u[2])
        assert second == int(v[1])
        assert int(v[2]) ^ (1-second) == int(w[2])
        assert int(v[3]) ^ second == int(w[3])
        assert int(v[4]) ^ int(v[2+second]) == int(w[4])
        yield k, p, first, u, second, k+6435, v, w


def check():
    for case in range(32):
        word = f'{case:05b}'
        straight = list(route(word, 4))
        changed_path = list(route(word, 4, True))
        assert len(straight) == len(changed_path) == 4
        assert straight[0][4] != changed_path[0][4]
        ordinary = list(replay(word, 8))
        changed = list(replay(word, 8, 'address'))
        low = list(replay(word, 8, 'low'))
        assert len(ordinary) == len(changed) == len(low) == 8
        for k, (trace, control) in enumerate(zip(ordinary, changed)):
            assert trace[0] == 80+3705*k
            mode, address = map(int, word[:2])
            assert trace[1] == mode ^ address ^ ((1-mode) & k)
            assert trace[3][1] != control[3][1]
            assert trace[3][1] == low[k][3][1]
            if k==0 and not mode and not address:
                assert ordinary[1][3][3] != low[1][3][3]
            if not mode and trace[3][1] == '0' and k+2 < len(ordinary):
                nxt = ordinary[k+1]
                assert int(nxt[3][3]) == int(trace[6][3]) ^ int(trace[6][2])
                assert ordinary[k+2][3][3] == nxt[6][3]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('word', nargs='?', default='00110', help='mode, address, low, high, target')
    parser.add_argument('--rounds', type=int, default=4)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--flip', action='store_const', dest='change', const='address',
                       help='invert only site 79 after tick 80')
    group.add_argument('--low', action='store_const', dest='change', const='low',
                       help='invert only site 4563 after tick 4565')
    group.add_argument('--route', action='store_const', dest='change', const='route',
                       help='show the middle and last bank')
    group.add_argument('--middle', action='store_const', dest='change', const='middle',
                       help='show this route with only site 1755 inverted after tick 1755')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        check()
        print('Checked 32 states, eight rounds, four routes and three one-cell changes.')
    if args.change in ('route', 'middle'):
        print(' Tick  ASXYT  Use  After  Sent   Tick  ASXYT  After')
        for tx, p, a, u, b, rx, v, w in route(args.word, args.rounds, args.change == 'middle'):
            print(f'{tx:5}  {p}   {a:2}  {u}   {b:2}   {rx:5}  {v}  {w}')
        raise SystemExit()
    print(' Tick  Sent   Tick  ASXYT  Read   Tick  ASXYT')
    for tx, sent, rx, before, bit, out, after in replay(args.word, args.rounds, args.change):
        print(f'{tx:5}   {sent:2}   {rx:5}  {before}   {bit:2}   {out:5}  {after}')
