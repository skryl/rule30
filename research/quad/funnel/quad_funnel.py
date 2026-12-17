"""Replay the two-source selector and check the whole right word.

The only inputs to the ordinary orbit are the initial row and elapsed
time. The separate integer update below follows the moving interface
and is used to check the simulator, never to modify its row.
"""

from __future__ import annotations

import argparse
from functools import lru_cache
from itertools import product

from research.quad.shuttle.quad_shuttle import BLOCK, evolve, inverse, line

PERIOD = 368
CONTROLS = 114629038077
REPLIES = 1326653440


def program(field: list[int], ticks: int, commands: int, replies: int = 0) -> list[int]:
    for i in reversed(range(ticks)):
        bit = commands >> i & 1
        right = replies >> i & 1
        field = [bit] + inverse(field, bit, right)
    return field


def prepend(field: list[int]) -> list[int]:
    field = line(field, 0)
    field = program(field, 4, 11)
    field = program([0] + field, 1, 1)
    field = program(field, 37, CONTROLS, REPLIES)
    for _ in range(29):
        field = program(field[1:], 10, 509)
    for t in reversed(range(14)):
        edge = evolve(BLOCK, t)
        field = inverse(field, edge & 1, edge >> 1 & 1)
    return [BLOCK >> i & 1 for i in reversed(range(28))] + field


@lru_cache(None)
def controller(count: int) -> int:
    field = [0]
    for _ in range(count):
        field = prepend(field)
    assert len(field) == PERIOD * count + 1
    return int(''.join(map(str, field)), 2)


def drive(value: int, commands: int, duration: int) -> int:
    for t in range(duration):
        value = (value << 1) ^ (commands >> t & 1) ^ (value | value >> 1)
    return value


def outbound(value: int, bank: int = 1, stride: int = 0) -> int:
    """The bits strictly to the right of the controller at access."""
    value = evolve(BLOCK | value << 28, 14)
    for _ in range(15 + 14 * bank + stride):
        value = drive(value, 509, 10) >> 1
    return drive(value, CONTROLS, 37)


def fold(value: int) -> int:
    """Five ticks. The selected bit becomes the new low record."""
    return drive(drive(value, 1, 1) << 1, 11, 4)


def collect(value: int, bank: int = 1) -> int:
    for _ in range(bank):
        value = drive(evolve(BLOCK | value << 28, 14), 213, 8)
    return value


def advance(value: int, bank: int = 1, stride: int = 0) -> int:
    return collect(fold(outbound(value, bank, stride)), bank)


def _undo_byte(packed: int) -> int:
    """Inverse of one right-moving tick on eight bits with two high neighbors."""
    prev = packed & 0x300
    for i in reversed(range(8)):
        bit = (packed >> i & 1) ^ bool(prev >> (i+1) & 3)
        prev |= bit << i
    return prev & 255


UNDO = tuple(map(_undo_byte, range(1024)))


def recover(current: int, age: int, bank: int = 1, stride: int = 0) -> int:
    """Decode the whole previous register externally, including old selectors."""
    if min(current, age, bank, stride) < 0:
        raise ValueError('expected nonnegative arguments')
    period = 206 + 162*bank + 10*stride
    block = current >> (age * (period-stride))
    data = bytearray(block.to_bytes((block.bit_length()+7)//8, 'big'))
    for _ in range(age*period):
        high = 0
        for index, byte in enumerate(data):
            old = UNDO[byte | high]
            data[index] = old
            high = (old & 3) << 8
    return int.from_bytes(data, 'big')


def mixed(data: int, schedule: str) -> list[int]:
    """An ordinary visit is '.', a source replacement 'a' or 'b', a record '0' or '1'."""
    if data < 0 or set(schedule) - set('.ab01'):
        raise ValueError('expected a nonnegative word and a schedule over .ab01')
    width = PERIOD * len(schedule)
    row = controller(len(schedule)) | (data << (width + 1))
    words = [data]
    for code in schedule:
        row = evolve(row, 341)
        width -= 341
        access = outbound(data)
        assert row >> (width + 16) == access
        p = data & 1
        if code in 'ab':
            logical = int(code == 'b')
            flip = logical ^ p ^ (access >> (1+p) & 1)
            row ^= flip << (width+17+p)
            access ^= flip << (1+p)
        row = evolve(row, 5)
        width -= 5
        stored = fold(access)
        assert row >> (width + 15) == stored
        if code in '01':
            flip = (stored & 1) ^ int(code)
            row ^= flip << (width+15)
            stored ^= flip
        row = evolve(row, 22)
        width -= 22
        data = collect(stored)
        assert row >> (width + 1) == data
        if code != '.':
            assert data & 1 == int(code in 'b1')
        words.append(data)
    return words


def stationary(data: int, count: int) -> list[tuple[int, int, int, int]]:
    """Each tuple gives the selector, raw sites 17 and 18, then the answer."""
    if data < 0 or count < 0:
        raise ValueError('expected a nonnegative word and number of visits')
    width = PERIOD * count
    row = controller(count) | (data << (width + 1))
    result = []
    for _ in range(count):
        old = row >> (width + 1) & 1
        row = evolve(row, 341)
        width -= 341
        c, a, b = (row >> (width + i) & 1 for i in (16, 17, 18))
        assert c == old and not (c and a)
        access = outbound(data)
        assert row >> (width + 16) == access
        v = 1 - b if c else a
        row = evolve(row, 5)
        width -= 5
        stored = fold(access)
        assert row >> (width + 15) == stored and stored & 1 == v
        row = evolve(row, 22)
        width -= 22
        data = collect(stored)
        assert row >> (width + 1) == data and data & 1 == v
        result.append((c, a, b, v))
    return result


def word(p: int, a: int, b: int) -> int:
    return 199066 ^ (217157 * p) ^ (1034 * a) ^ (270336 * b)


def replay(p: int, a: int, b: int, source: int | None = None,
           record: int | None = None, show: bool = False) -> None:
    """The first edit chooses either a data cell or the record."""
    assert source is None or record is None
    width = 5 * PERIOD
    ctrl = controller(5)
    row = ctrl | (word(p, a, b) << (width + 1))
    mask = (1 << 400) - 1
    header = ctrl >> (width - 399) & mask
    u = b if p else a
    v = source if source is not None else u
    w = record if record is not None else v
    z = b if w else a
    trace = {
        0: {1: p, 11: a, 14: b},
        341: {16: p, 17 + p: u ^ p},
        346: {15: v},
        368: {1: w},
        709: {16: w, 17 + w: z ^ w},
        714: {15: z},
        736: {1: z},
        1077: {16: z},
    }
    if source is None:
        trace[346].update({16: p, 355: a, 362: b})
    for t in range(3 * PERIOD):
        if t in trace:
            points = trace[t]
            actual = {i: row >> (width - t + i) & 1 for i in points}
            assert actual == points, (t, actual, points)
            if show:
                print(f'{t:5d}  ' + '  '.join(f'x[{i}]={v}' for i, v in actual.items()))
        if t == 341 and source is not None:
            row ^= (u ^ source) << (width - t + 17 + p)
            if show:
                print(f'        set x[{17+p}]={source^p} and resume Rule 30')
        if t == 346 and record is not None:
            row ^= (v ^ record) << (width - t + 15)
            if show:
                print(f'        set x[15]={record} and resume Rule 30')
        if source is None and record is None:
            window = row >> (width - t - 399)
            tagged = window & mask == header
            assert tagged == (t % PERIOD == 0)
            if tagged:
                assert window >> 400 & 1 == (p, w, z)[t // PERIOD]
        row ^= (row >> 1) | (row >> 2)


def check() -> None:
    for p, a, b in product(range(2), repeat=3):
        replay(p, a, b)
        for d in range(2):
            replay(p, a, b, source=d)
            replay(p, a, b, record=d)
    print('Passed 8 ordinary runs, 32 single-cell tests and all detector positions.')
    for data in (0, 1, 2, 3, 0x73a4, 0x42fa1):
        stationary(data, 12)
    print('Passed 12 visits for each of 6 additional words.')


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    edits = parser.add_mutually_exclusive_group()
    edits.add_argument('--source', type=int, choices=(0, 1), help='logical bit on the first read')
    edits.add_argument('--record', type=int, choices=(0, 1), help='new value of the first record')
    edits.add_argument('--archive', metavar='SCHEDULE',
                       help='reconstruct prior words. Use . for ordinary, a/b for source 0/1, '
                            '0/1 for record replacement')
    parser.add_argument('bits', nargs='?', default='010', help='three binary digits P A B')
    args = parser.parse_args()
    if len(args.bits) != 3 or set(args.bits) - set('01'):
        parser.error('expected three binary digits')
    if args.check:
        check()
    elif args.archive is not None:
        if set(args.archive) - set('.ab01'):
            parser.error('expected a schedule over .ab01')
        words = mixed(word(*map(int, args.bits)), args.archive)
        for age, expected in enumerate(reversed(words)):
            old = recover(words[-1], age)
            assert old == expected
            print(f'Age {age:3}, selector {old & 1}, {old.bit_length()} bits verified')
    else:
        replay(*map(int, args.bits), source=args.source, record=args.record, show=True)


if __name__ == '__main__':
    main()
