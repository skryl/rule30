"""Replay both stationary shuttles on one physical Rule 30 row.

The initial data has four disjoint fields. All controller bits live in
the initial row. No step consults the description of the controller.
The optional diagnostic replaces just site 43 at tick 1393.
"""

from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import product

BLOCK = 0x1216DD9
NEAR = (1, 2)
FAR = (3, 4)
PERIOD = 2270


def evolve(x: int, ticks: int) -> int:
    for _ in range(ticks):
        x ^= (x >> 1) | (x >> 2)
    return x


def inverse(field: list[int], center: int, right: int) -> list[int]:
    out = []
    for value in field:
        center, right = value ^ (center | right), center
        out.append(center)
    return out


def command(field: list[int], ticks: int, pattern: int) -> list[int]:
    for i in reversed(range(ticks)):
        bit = pattern >> i & 1
        field = [bit] + inverse(field, bit, 0)
    return field


def line(field: list[int], hops: int) -> list[int]:
    field = command(field, 8, 213)
    for _ in range(hops):
        field = command(field[1:], 10, 509)
    for t in reversed(range(14)):
        edge = evolve(BLOCK, t)
        field = inverse(field, edge & 1, edge >> 1 & 1)
    return [BLOCK >> i & 1 for i in reversed(range(28))] + field


def stage(field: list[int], bank: int, port: int, stride: int = 0) -> list[int]:
    for _ in range(port):
        field = line(field, 0)
    field = command(field, 1, 1)
    field = line(field, 14 * (port + 1) + stride)
    for _ in range(bank):
        field = line(field, 0)
    return line(field, 14 * (bank + 1))


@lru_cache(None)
def controller(rounds: int) -> int:
    field = [0]
    for _ in range(rounds):
        field = stage(stage(field, *FAR), *NEAR)
    assert len(field) == PERIOD * rounds + 1
    return int(''.join(map(str, field)), 2)


def word(p: int, q: int, a: int, b: int) -> int:
    return 145606 ^ p ^ (4106 * q) ^ (1664 * a) ^ (16384 * b)


def replay(p: int, q: int, a: int, b: int, change: int | None = None,
           rounds: int = 2, show: bool = False) -> None:
    assert rounds >= 2
    width = rounds * PERIOD
    row = controller(rounds) | (word(p, q, a, b) << (width + 1))
    c = 1 - (p | q)
    selected = c if change is None else change
    times = {
        0: {1: p, 4: q, 11: a, 15: b},
        302: {15: p}, 324: {1: p},
        766: {29: p, 30: (1 - p) & q}, 767: {29: c}, 811: {1: c},
        1393: {43: c, 1404: a, 1408: b}, 1459: {1: selected},
        2181: {57: selected},
    }
    if selected:
        times.update({2182: {57: 0}, 2270: {1: 0}, 2572: {15: 0},
                      2594: {1: 0}, 3036: {29: 0, 30: b},
                      3037: {29: 1-b}, 3081: {1: 1-b},
                      3663: {43: 1-b}, 3729: {1: 1-b}})
    else:
        times[2181][58] = a
        times.update({2182: {57: 1-a}, 2270: {1: 1-a},
                      2572: {15: 1-a}, 2594: {1: 1-a}})
    previous = 0
    for t, points in sorted(times.items()):
        actual = evolve(row, t - previous)
        previous = t
        values = {i: actual >> (width - t + i) & 1 for i in points}
        assert values == points, (t, values, points)
        if show:
            print(f'{t:5d}  ' + '  '.join(f'x[{i}]={v}' for i, v in values.items()))
        row = actual
        if t == 1393 and change is not None:
            row ^= (change ^ c) << (width - t + 43)
            if show:
                print(f'        set x[43]={change} and resume Rule 30')


def check_reports() -> None:
    """Check both full detectors on two periods, for each input."""
    # Four controller blocks give enough left context to see site
    # -2302 at tick 4539. Only the first two periods are displayed.
    ctrl = controller(4)
    mask = (1 << 2303) - 1
    headers = {ctrl >> (4 * PERIOD - 2302) & mask: 0,
               evolve(ctrl, 811) >> (4 * PERIOD - 811 - 2302) & mask: 811}
    assert len(headers) == 2
    for p, q, a, b in product(range(2), repeat=4):
        row = ctrl | word(p, q, a, b) << (4 * PERIOD + 1)
        reports = {}
        for t in range(2 * PERIOD):
            window = row >> (4 * PERIOD - t - 2302)
            tag = headers.get(window & mask)
            if tag is not None:
                assert t % PERIOD == tag
                reports[t] = window >> 2303 & 1
            row ^= (row >> 1) | (row >> 2)
        assert list(reports) == [0, 811, 2270, 3081]
        c = 1 - (p | q)
        assert reports[0] == p and reports[811] == c
        assert reports[3081 if c else 2270] == 1 - (b if c else a)
    print('Passed all stationary detector checks through tick 4539.')


def check() -> None:
    for inputs in product(range(2), repeat=4):
        for change in (None, 0, 1):
            replay(*inputs, change)
    print('Passed all 16 ordinary runs and 32 record substitutions.')
    check_reports()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--change', type=int, choices=(0, 1))
    parser.add_argument('bits', nargs='?', default='0010', help='four binary digits P Q A B')
    args = parser.parse_args()
    if len(args.bits) != 4 or set(args.bits) - set('01'):
        parser.error('expected four binary digits')
    if args.check:
        check()
    else:
        replay(*map(int, args.bits), change=args.change, show=True)


if __name__ == '__main__':
    main()
