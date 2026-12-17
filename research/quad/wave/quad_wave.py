"""Replay the carry-controlled memory in ordinary Rule 30.

All windows are sampled at physical site j+t. The packed triangular update
is used only for finding carry positions and preparing finite initial data.
The orbit runner independently checks those predictions.
"""

from __future__ import annotations

import argparse
from itertools import product

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row

HEAD, WALL = 0x4516F2, 3166
LEAD = 68, 154, 1024
FAR = 130, 212, 250


def bits(s: str, n: int) -> tuple[int, ...]:
    if len(s) != n or set(s) - {'0', '1'}:
        raise ValueError(f'expected {n} bits')
    return tuple(map(int, s))


def seed(header: str, payload: str = '') -> Row:
    bits(header, 4)
    start = -4-len(payload)
    left = ''.join(str(WALL >> (k % 17) & 1) for k in range(start-1, start-18, -1))
    return Row((header+payload)[::-1] + f'{HEAD:023b}'[::-1], start, left, '0')


def machine(a: int, data: str, payload: str = '') -> Row:
    """Encode the selector and arbitrary D,E,F at tick 68."""
    if a not in (0, 1):
        raise ValueError('the selector is a bit')
    d, e, f = bits(data, 3)
    d ^= a
    return seed(f'11{1-a}1', f'{d}{e ^ (1-d)}{f ^ (a | (1-d))}'+payload)


def advance(x: int, t: int) -> int:
    for _ in range(t):
        x ^= (x >> 1) | (x >> 2)
    return x


def delay(j: int) -> int:
    return 8*((-10*(j+1)) % 17)


def load(row: Row, j: int, t: int, header: str) -> Row:
    """Solve the finite four-site input problem with all other sites fixed."""
    bits(header, 4)
    if t < 0 or j >= 0:
        raise ValueError('negative ray and nonnegative tick required')
    start = min(row.start, j-3)
    left = cone(row, start-17, start)[::-1]
    high = cone(row, j+1, 23)
    word = int(high[::-1], 2) << 4
    for raw in range(16):
        if advance(word | raw, t) & 15 == int(header, 2):
            return Row(cone(row, start, j-3) + f'{raw:04b}'[::-1] + high,
                       start, left, row.right)
    raise AssertionError('no four-site input')


def taps(row: Row, count: int, backend: str = 'auto'):
    """Compare exact packed carry locations to the raw physical orbit.

    The argument is a seed from this module, so every ray at or above 23
    is blank forever. Start with a short finite prefix and widen if needed.
    """
    if count < 1:
        raise ValueError('positive number of taps required')
    start = min(row.start, -32)
    while True:
        x = initial = int(cone(row, start, 23)[::-1], 2)
        j, prev = [], 0
        for i in range(count):
            t = 1024 << i
            x = advance(x, t-prev)
            prev = t
            if x == initial:
                start *= 2
                break
            j.append(start+(x ^ initial).bit_length()-1)
        else:
            break
    windows = [(1024 << i, (1024 << i)+k, 23-k) for i, k in enumerate(j)]
    name, actual = sample(row, windows, backend)
    for i, (k, values) in enumerate(zip(j, actual, strict=True)):
        want = str(1-row[k])+cone(row, k+1, 23)
        if values != want or (i and k >= j[i-1]):
            raise AssertionError((i, k, values, want))
    return name, j


def verify(row, checks, backend, edit):
    """Checks use descending ray order. The runner uses increasing sites."""
    checks.sort()
    windows = [(t, t+j-len(s)+1, len(s)) for t, j, s in checks]
    name, actual = sample(row, windows, backend, flip=edit)
    for (t, j, want), got in zip(checks, actual, strict=True):
        if got[::-1] != want:
            raise AssertionError((t, j, want, got[::-1]))
    return name


def gate(header: str, j: int = -1, backend: str = 'auto', flip: str | None = None):
    """Check one leading or remote gate, with optional one-site intervention."""
    c, b, a, z = bits(header, 4)
    if j == -1:
        row, origin, offsets = seed(header), 0, LEAD
    elif j < -760:
        origin, offsets = delay(j), FAR
        row = load(seed('0000'), j, origin, header)
    else:
        raise ValueError('use ray -1 or a ray below -760')
    first, second, finish = (origin+t for t in offsets)
    c ^= 1
    b ^= c
    a ^= 1-c
    checks = [(origin, j, header), (first, j, f'{c}{b}{a}{z}')]
    edit = None
    if flip is not None:
        if flip not in ('b', 'a'):
            raise ValueError('flip b or a')
        edit = first, first+j-(1 if flip == 'b' else 2)
        b ^= int(flip == 'b')
        a ^= int(flip == 'a')
    checks.extend([(second, j, f'{1-c}{1-b}{a ^ b}{z ^ (1-b)}'),
                   (finish, j, f'{c}{b ^ c}{a ^ (1-c)}{z ^ (b if c else a)}')])
    return verify(row, checks, backend, edit)


def replay(a: int, data: str, rounds: int = 2, backend: str = 'auto',
           flip: str | None = None):
    """Each round spans 8192 ticks. An undo experiment ends at its receiver."""
    if rounds < 1 or flip not in (None, 'selector', 'undo'):
        raise ValueError('positive rounds and known edit required')
    row = machine(a, data)
    d, e, f = bits(data, 3)
    edit = None
    checks = [(0, -1, f'11{1-a}1'), (68, -1, f'01{a}1{data}')]
    if flip == 'selector':
        edit = 68, 68-3
        a ^= 1
    trace = []
    for i in range(2*rounds):
        launch = 68+4096*i
        if i:
            checks.append((launch, -1, f'01{a}1{d}{e}{f}'))
        t = launch+2048
        p, q, r = d ^ a, e ^ (1-a), f ^ ((1-a) & (1-d))
        checks.append((t, -1, f'01{a}{1-a}{p}{q}{r}'))
        selected = p if a else q
        if flip == 'undo':
            edit = t, t-(5 if a else 6)
            selected ^= 1
        trace.append((t, -4 if a else -6, d, e, p, q, r ^ selected))
        checks.append((t+22, -7, str(r ^ selected)))
        if flip == 'undo':
            break
        checks.append((t+236, -6, f'{q ^ p}{r ^ (1-p)}'))
        if i % 2:
            orig = bits(data, 3)
            checks.append((t+1796, -1, f'01{a}1{data[:2]}{orig[2] ^ orig[1-a]}'))
        e ^= a
        f ^= a & (1-d)
    if flip != 'undo':
        checks.append((68+8192*rounds, -1, f'01{a}1{data}'))
    return verify(row, checks, backend, edit), trace


def check(backend: str):
    for s in range(16):
        header = f'{s:04b}'
        for j in (-1, -804):
            for flip in (None, 'b', 'a'):
                gate(header, j, backend, flip)
    for a, v in product(range(2), range(8)):
        for flip in (None, 'selector', 'undo'):
            name, _ = replay(a, f'{v:03b}', 2, backend, flip)
    print(f'Passed 48 ordinary and 96 diagnostic orbits using {name}.')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--selector', type=int, choices=(0, 1), default=1)
    parser.add_argument('--data', default='010')
    parser.add_argument('--rounds', type=int, default=2)
    parser.add_argument('--backend', default='auto')
    parser.add_argument('--flip', choices=('selector', 'undo'))
    parser.add_argument('--taps', type=int)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.check:
        check(args.backend)
        return
    if args.taps:
        if args.flip:
            parser.error('the tap chart uses an unedited orbit')
        name, sites = taps(machine(args.selector, args.data), args.taps, args.backend)
        print(f'{name} carry rays at periods 1024, 2048, ...', sites)
        return
    name, trace = replay(args.selector, args.data, args.rounds, args.backend, args.flip)
    print(name, 'single-edit diagnostic' if args.flip else 'ordinary orbit')
    print('   tick    carry ray    DE before    DE after    F 22 ticks later')
    for t, j, d, e, p, q, f in trace:
        print(f'{t:7} {j:12} {d:10}{e} {p:9}{q} {f:19}')


if __name__ == '__main__':
    main()
