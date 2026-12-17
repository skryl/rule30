#!/usr/bin/env python3
"""A continuously watched pattern that suppresses unlabelled writes."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass.write.compass_write import PERIOD, TABLE, boot, branch, command_block, finish, pack, start, write
from research.general.traveling_nand.front import tick


class Detector(NamedTuple):
    left: int
    width: int
    word: int


@lru_cache(maxsize=8)
def label(code):
    """The pattern at an answer looking for the next commands in code."""
    tape = b''
    for command in reversed(code):
        tape = command_block(command, tape)
    n = PERIOD*len(code) if code else 1977
    prefix = boot(branch(tape))[:n]
    assert len(prefix) == n
    return Detector(296-n, n+1, pack(prefix) | (1 << n))


def replay(w, program, code):
    """Read every tick in a crop of the phase-correct short compiler."""
    d = label(code)
    width = PERIOD + max(0, -d.left)
    tape = finish(len(program), width)
    for command in reversed(program):
        tape = command_block(command, tape)
    state = start(w)
    x = pack(tape) | (state << len(tape))
    mask = (1 << d.width)-1
    hits = []
    for t in range(PERIOD*(len(program)+1)):
        i, j = divmod(t, PERIOD)
        hit = (x >> (len(tape)+d.left-t)) & mask == d.word
        if hit:
            hits.append(t)
        if i < len(program) and j == 953:
            state, _, answer = write(state, program[i])
            assert hit == bool(answer and program.startswith(code, i+1))
        else:
            assert not hit
        x = tick(x)
    return hits


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('inputs', choices=('00', '01', '10', '11'), default='11', nargs='?')
    parser.add_argument('--table', type=int, choices=range(16), default=7,
                        help='Boolean table with address 2*A+B, default NAND')
    args = parser.parse_args()
    print(replay(TABLE[args.table], args.inputs+'SI', 'I'))
