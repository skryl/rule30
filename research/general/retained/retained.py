#!/usr/bin/env python3
"""Two overlapping banks with a 512-tick control word and a 174-tick gap."""

from argparse import ArgumentParser

PROGRAM = 0xb299a0
WIRES = 'AXYTR'


def replay(input_word='10000', count=3, flip=None):
    if len(input_word) != 5 or set(input_word)-{'0', '1'} or count <= 0:
        raise ValueError('Use five bits AXYTR and a positive round count.')
    x = (PROGRAM << 5) | int(input_word, 2)
    events = {}
    start = 0
    for t in range(512*count+1):
        if (x >> 5) == PROGRAM:
            if t:
                assert t-start == 512
                events[512] = format(x & 31, '05b')
                yield events
            events = {}
            start = t
        if t-start in (0, 94, 108, 240, 304, 338):
            events[t-start] = format(x & 31, '05b')
        if t == 338 and flip:  # A single after-sample diagnostic only.
            x ^= 1 << (4-WIRES.index(flip))
        x ^= (x >> 1) | (x >> 2)


def verify(q, flip=None):
    a, x, y, t, r = map(int, q[0])
    u, v, w, d, b, n = (tuple(map(int, q[i])) for i in (94,108,240,304,338,512))
    assert u[:4] == (1-a, x^(1-a), y^a, t^(y if a else x))
    assert v[1] == u[1]
    assert w[2:] == (v[2]^(1-v[1]), v[3]^v[1], v[4]^(v[3] if v[1] else v[2]))
    assert d[:3] == (1-a, x, y^u[1])
    assert b[:3] == (d[0], d[1]^(1-d[0]), d[2]^d[0])
    assert b[:3] == (1-a, x^a, y^x)
    assert n[:3] == tuple(b[i]^int(flip == WIRES[i]) for i in range(3))


def check():
    for value in range(32):
        word = f'{value:05b}'
        normal = list(replay(word, 8))
        for flip in (None, 'A', 'X', 'Y'):
            runs = list(replay(word, 8, flip))
            assert len(runs) == 8
            for k, q in enumerate(runs):
                verify(q, flip if k == 0 else None)
            if flip == 'X':
                assert runs[1][108][1] != normal[1][108][1]
                assert runs[1][338][2] != normal[1][338][2]
                assert runs[2][0][2] != normal[2][0][2]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('word', nargs='?', default='10000', help='five initial bits AXYTR')
    parser.add_argument('--flip', choices='AXY', help='one change after sampling tick 338')
    parser.add_argument('--rounds', type=int, default=3)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        check()
        print('Checked all 32 inputs and all three one-bit tests over eight rounds.')
    print(' round start  +94    +108   +240   +304   +338   +512')
    for k, q in enumerate(replay(args.word, args.rounds, args.flip)):
        verify(q, args.flip if k == 0 else None)
        print(f'{k:5}', *(q[t] for t in (0,94,108,240,304,338,512)), sep='  ')
