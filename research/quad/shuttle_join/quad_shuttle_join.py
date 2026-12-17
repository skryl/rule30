"""Two different physical sources, one common detector and record."""

from __future__ import annotations

import argparse
from itertools import product

from research.quad.shuttle.quad_shuttle import PERIOD, controller


def word(p: int, q: int, a: int, b: int) -> int:
    return 1134980 ^ (394573 * p) ^ (1572864 * q) ^ (28672 * a) ^ (2096 * b)


def replay(p: int, q: int, a: int, b: int, record: int | None = None,
           source: int | None = None, show: bool = False) -> None:
    width = 4 * PERIOD
    ctrl = controller(4)
    row = ctrl | (word(p, q, a, b) << (width + 1))
    c = 1 - (p | q)
    s = c if record is None else record
    u = b if s else a
    v = u if source is None else source
    trace = {
        0: {1: p, 20: q, 14: a, 5: b},
        302: {15: p}, 324: {1: p},
        766: {29: p, 30: (1-p) & q},
        767: {29: c}, 811: {1: c},
        1393: {43: c, 1408: a, 1074: b}, 1459: {1: s},
        2181: {57: s}, 2182: {57: 0 if s else 1-v},
        2270: {1: 0 if s else 1-v},
        2572: {15: 0 if s else 1-v},
        2594: {1: 0 if s else 1-v},
        3036: {29: 0 if s else 1-v, 30: 1-b if s else 0},
        3037: {29: v}, 3081: {1: v},
        3663: {43: v}, 3729: {1: v}, 4451: {57: v},
    }
    if not s:
        trace[2181][58] = a
    # The 811-phase detector uses a 2303-cell header followed by site 1.
    first = ctrl
    for _ in range(811):
        first ^= (first >> 1) | (first >> 2)
    mask = (1 << 2303) - 1
    header = first >> (width - 811 - 2302) & mask
    reports = {}
    for t in range(2 * PERIOD):
        if t in trace:
            points = trace[t]
            actual = {i: row >> (width-t+i) & 1 for i in points}
            assert actual == points, (t, actual, points)
            if show:
                print(f'{t:5d}  ' + '  '.join(f'x[{i}]={v}' for i, v in actual.items()))
        if t == 1393 and record is not None:
            row ^= (record ^ c) << (width - t + 43)
            if show:
                print(f'        set x[43]={record} and resume Rule 30')
        if t == (3036 if s else 2181) and source is not None:
            i = 30 if s else 58
            row ^= (source ^ u) << (width - t + i)
            if show:
                print(f'        set x[{i}]={source ^ s} and resume Rule 30')
        window = row >> (width-t-2302)
        if window & mask == header:
            reports[t] = window >> 2303 & 1
        row ^= (row >> 1) | (row >> 2)
    assert reports == {811: c, 3081: v}


def check() -> None:
    for p, q, a, b in product(range(2), repeat=4):
        for record, source in product((None, 0, 1), repeat=2):
            replay(p, q, a, b, record, source)
    print('Passed 144 runs through tick 4539, including every detector position.')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--record', type=int, choices=(0, 1), help='new selector record')
    parser.add_argument('--source', type=int, choices=(0, 1), help='new logical data bit')
    parser.add_argument('bits', nargs='?', default='0010', help='four binary digits P Q A B')
    args = parser.parse_args()
    if len(args.bits) != 4 or set(args.bits) - set('01'):
        parser.error('expected four binary digits')
    if args.check:
        check()
    else:
        replay(*map(int, args.bits), record=args.record, source=args.source, show=True)


if __name__ == '__main__':
    main()
