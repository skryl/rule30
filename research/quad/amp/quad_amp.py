"""Compile paired writes and replay them on exact ordinary Rule 30 cones.

The encoder solves for the low bits of an eight-tick predecessor. The
independent orbit runner then checks the actual cells at all read times.
Coordinates in the encoder are rays. A ray j is at site j+t at tick t.
"""

from __future__ import annotations

import argparse
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


PACKETS = (256, 1280, 6182, 7846)
MARKERS = (2, 3, 6, 7, 18, 19)
BLANK = '010'
TILE = 0x28FF887652C
LEVEL_ONE = 8192


def words(program: str) -> list[str]:
    """Read the three bits D, E, Z of each instruction in order."""
    if len(binary(program)) % 3:
        raise ValueError('expected a sequence of three-bit instructions')
    return [program[i:i+3] for i in range(0, len(program), 3)]


def packet(op: str) -> int:
    if len(binary(op)) != 3:
        raise ValueError('expected the three bits D, E, Z')
    return PACKETS[int(op[:2], 2)] + int(op[-1])


def _wall(skip: int, count: int) -> str:
    return ''.join(str(TILE >> ((-1-i) % 46) & 1) for i in range(skip, skip+count))


@lru_cache(maxsize=65536)
def _drive(high: int) -> int:
    """Bit zero of eight updates on the upper sixteen bits and a low zero."""
    x = high << 1
    for _ in range(8):
        x ^= x >> 1 | x >> 2
    return x & 1


@lru_cache(maxsize=1)
def stock() -> str:
    """Derive the fixed supply in descending ray order."""
    p = packet(BLANK)
    state = p | 2 << 14
    s = f'{p:014b}'
    for i in range(14, 506 + 2*46):
        b = _drive(state) ^ (state >> 13 & 1)
        state = (state << 1 | b) & 65535
        s += str(b)
    if s[506:] != _wall(506, 2*46):
        raise AssertionError('unexpected stock period')
    return s[:506]


def initial(q: int, program: str) -> Row:
    """Encode a finite list with the same absolute periodic left wall."""
    if q not in (0, 1):
        raise ValueError('the initial command must be a bit')
    tail = stock()
    for op in reversed(words(program)):
        p = packet(op)
        state = p | 2 << 14
        bits = [f'{p:014b}']
        for target in tail + _wall(len(tail), 400):
            b = _drive(state) ^ int(target)
            state = (state << 1 | b) & 65535
            bits.append(str(b))
        tail = ''.join(bits)
    return Row(tail[::-1] + str(int(q)) + '1', -len(tail), _wall(len(tail), 46), '0')


def _run(q, program, visits, backend, flip):
    row = initial(q, program)
    ops = words(program)

    def instr(k):
        return ops[k] if k < len(ops) else BLANK

    def cue(k):
        v = q ^ (max(0, k-len(ops)) % 2)
        for op in ops[:k]:
            v ^= int(op[1]) ^ int(op[2])
        return v

    # A diagnostic flips a single physical write after sampling its tick.
    edit = None
    a, which = -1, ''
    if flip is not None:
        a, which = flip
        if a < 0 or which not in ('D', 'E') or not any(t == 8*a and k == a for k, t in visits):
            raise ValueError('flip a D or E write at a sampled first launch')
        t = 8*a + 2
        edit = (t, t - 14*a - (2 if which == 'D' else 4))

    windows = []
    for index, (k, t) in enumerate(visits):
        j = -14*k
        for delta, offset, width in ((0, -14, 19), (2, -4, 4), (3, -3, 1),
                                     (8, -18, 9), (10, -18, 3)):
            windows.append((t+delta, t+delta+j+offset, width, index, delta))
    windows.sort()
    name, observed = sample(row, [w[:3] for w in windows], backend, flip=edit)
    bits = {(w[3], w[4]): s for w, s in zip(windows, observed)}
    trace = []
    for index, (k, t) in enumerate(visits):
        qk = cue(k) ^ int(which == 'E' and a < k)
        d, e, z = map(int, instr(k))
        before = bits[index, 0]
        if not (a == k and t != 8*k):
            # A diagnostic return is guaranteed starting at the written phase.
            assert int(before[0:14][::-1], 2) == packet(instr(k))
            assert int(before[14:][::-1], 2) in MARKERS and int(before[14]) == qk
        ew, echo, dw, gap = map(int, bits[index, 2])
        if k == a and t == 8*k:
            dw ^= int(which == 'D')
            ew ^= int(which == 'E')
        assert dw == d ^ (1-qk) ^ int(k == a and which == 'D')
        assert ew == e ^ qk ^ int(k == a and which == 'E')
        if not qk:
            assert not gap and int(bits[index, 3]) == echo ^ dw

        b = bits[index, 8]
        p = int(b[4])
        d2, e2, _ = map(int, instr(k+1))
        assert b[:4] == f'{e2}{d2}{d2}0'
        assert int(b[4:][::-1], 2) in MARKERS and p == ew ^ z
        ew2, _, dw2 = map(int, bits[index, 10])
        assert (dw2, ew2) == (d2 ^ (1-p), e2 ^ p)
        trace.append((k, t, qk, dw, ew, p, dw2, ew2))
    return name, trace


def replay(q: int, program: str, count: int, backend='auto', *, flip=None):
    """Return (stage, tick, command, D', E', outgoing command, next D', next E')."""
    if count < 1:
        raise ValueError('at least one stage is required')
    return _run(q, program, [(k, 8*k) for k in range(count)], backend, flip)


def archive(q: int, program: str, backend='auto', *, change=None):
    """Check two simultaneous stations through tick 65,546.

    An optional diagnostic change targets one write at tick two only.
    """
    n = LEVEL_ONE
    visits = [(0, 0), (0, 8*n), (n, 8*n)]
    flip = None if change is None else (0, change)
    return _run(q, program, visits, backend, flip)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('program', nargs='?', default='010110001')
    parser.add_argument('--q', type=int, default=1)
    parser.add_argument('--count', type=int, default=6)
    parser.add_argument('--archive', action='store_true')
    parser.add_argument('--change', choices=('D', 'E'))
    parser.add_argument('--backend', default='auto')
    args = parser.parse_args()
    if args.archive:
        engine, result = archive(args.q, args.program, args.backend, change=args.change)
    else:
        edit = (0, args.change) if args.change else None
        engine, result = replay(args.q, args.program, args.count, args.backend, flip=edit)
    print(engine, 'diagnostic' if args.change else 'ordinary')
    print('stage tick Q written-D written-E next-Q next-D next-E')
    for line in result:
        print(*line)
