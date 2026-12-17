#!/usr/bin/env python3
"""Compare two distances at a fixed window, optionally feeding a live counter."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass.overview.compass import LEFT, PERIOD, stock, stock_word
from research.compass.feedback.compass_feedback import inverse, receiver
from research.general.traveling_nand.front import tick

REPORTS = {426: '<', 122: '=', 123: '>'}
UNIT = 4141
STEP = 606


class Report(NamedTuple):
    time: int
    word: int
    order: str
    equal: int
    counts: tuple


def background(start, size):
    """Bit zero corresponds to physical site start at tick zero."""
    tile = sum(stock(start+j) << j for j in range(PERIOD))
    count = (size+PERIOD-1)//PERIOD
    return (tile * (((1 << (PERIOD*count))-1) // ((1 << PERIOD)-1))) % (1 << size)


@lru_cache(maxsize=24)
def control(k, commands, length):
    """For every n, the same extension to the left of the flipped bit."""
    target = receiver(commands, length)
    cols = inverse(target, UNIT*k+4, -UNIT*k-1, toggle=1)
    return int('0'+''.join(map(str, cols)), 2)


def prepare(k, n, commands=None):
    """Prepare a window covering every observation's entire Rule 30 light cone.

    Return the index of site zero and the row packed with lower sites first.
    A bare comparison uses only the two defects on the original periodic stock.
    """
    if min(k, n) < 0:
        raise ValueError("Use nonnegative distances")
    if commands is not None and set(commands) - {'0', '1'}:
        raise ValueError("Counter commands must be binary")
    extension = 0 if commands is None else 987 + 940*(1+len(commands))
    origin = UNIT*k+1+extension
    last = max(UNIT*k+8, STEP*n+31)
    if commands is not None:
        last = max(last, UNIT*k+842+820*len(commands)+202*(1+len(commands))+31)
    row = background(-UNIT*k-1, last+UNIT*k+2) ^ 1
    row <<= extension
    if commands is not None:
        row |= control(k, commands, extension)
    head = origin+STEP*n
    row = (row & ~(((1 << 31)-1) << head)) | (LEFT << head)
    return origin, row


def detect(origin, row):
    """First report. No search schedule, operand or expected answer is supplied."""
    for t in range(origin):
        word = (row >> (origin-t-1)) & 511
        if word in REPORTS:
            for _ in range(4):
                row = tick(row)
            return t, word, row
        row = tick(row)
    raise ValueError("No report in the prepared window")


def replay(k, n, commands=None, flip=False):
    if commands is not None and n < k:
        raise ValueError("The counter continuation needs k ≤ n")
    if flip and commands is None:
        raise ValueError("Supply counter commands to test the equality bit")
    origin, row = prepare(k, n, commands)
    t, word, row = detect(origin, row)
    equal = (row >> (origin-t-1)) & 1
    counts = []
    if commands is not None:
        if flip:
            row ^= 1 << (origin-t-1)
        for _ in range(838):
            row = tick(row)
        for i in range(len(commands)+1):
            pos = origin-t-988-940*i
            delta = (row >> pos) ^ stock_word(i+1)
            first = (delta & -delta).bit_length()-1
            value = 0 if first == 3 else (first+2)//202
            assert first == (202*value-2 if value else 3)
            counts.append(value)
            if i < len(commands):
                assert ((row >> (pos-1)) & 1) == 1-int(commands[i])
                for _ in range(820):
                    row = tick(row)
    return Report(t, word, REPORTS[word], equal, tuple(counts))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int)
    parser.add_argument('n', type=int)
    parser.add_argument('--commands')
    parser.add_argument('--flip', action='store_true')
    args = parser.parse_args()
    try:
        report = replay(args.k, args.n, args.commands, args.flip)
    except ValueError as error:
        parser.error(str(error))
    sites = f"{report.word:09b}"[::-1]
    print(f"Tick {report.time}, sites −1 to 7 read {sites} ({report.word})")
    print(f"{args.k} {report.order} {args.n}")
    print(f"Tick {report.time+4}, site 3 holds {report.equal}")
    if args.flip:
        print("Diagnostic copy with this single bit inverted")
    if report.counts:
        print(f"From tick {report.time+842}, every 820 ticks")
        print(" → ".join(map(str, report.counts)))
