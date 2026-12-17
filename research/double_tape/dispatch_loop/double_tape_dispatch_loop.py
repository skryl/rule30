#!/usr/bin/env python3
"""Physical carry feedback on the same row as the first two-counter reply."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.double_relay.guard.double_relay_guard import _back, _bits, _border
from research.double_tape.overview.double_tape import _natural
from research.double_tape.dispatch.double_tape_dispatch import (
    Instruction, MASK, PACKET, PIVOTS, State, _bit, _step, counter,
)
from research.double_tape.infinite.double_tape_infinite import block
from research.double_tape.wave.double_tape_wave import first
from research.general.orbits.orbits import cone
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row


def alternating(rounds):
    _natural(rounds)
    return tuple((i % 2, i % 2) for i in range(rounds))


def certificates():
    """Check all packet rewrites and edits without assuming a clean tail."""
    for c, pivot in enumerate(PIVOTS):
        width = c+1
        duration = 138+7*c
        assert width+pivot == 2*duration
        for p, z in enumerate(PACKET[c]):
            x = z ^ 1
            for _ in range(56):
                x = _step(x)
            assert x == PACKET[1-c][1-c]
            for polarity in (0, 1):
                x = (z << width) | polarity
                y = evolve(x, 35) ^ (1 << (width+pivot-70))
                assert evolve(x, duration) & 3 == 2+(p ^ polarity)
                assert evolve(y, duration-35) & 3 == 2+(1 ^ p ^ polarity)
        for q in (0, 1):
            for z in PACKET[q]:
                x = evolve(4946+c | (z << 16), 8)
                assert x & 3 == 2+c
                assert (_bit(x, 6), _bit(x, 3)) == (1-q, 0)
                for _ in range(63):
                    x = _step(x)
                assert x == PACKET[c][q ^ c]


@lru_cache(maxsize=2)
def _material(n):
    return "".join(_bits(block(i), 16) for i in reversed(range(n)))


def _prepend(data, word, ticks, backend):
    return _back(data, ticks, _border(packed(word), ticks), backend)+word


@lru_cache(maxsize=8)
def _tape(commands, backend):
    """The exact finite prefix needed for this many rounds of Guarded.tape."""
    data = ""
    for c, b in reversed(commands):
        if c not in (0, 1) or b not in (0, 1):
            raise ValueError("expected a branch and a polarity bit")
        # The lower tape uses only the common packet prefix through
        # pivot-1. The bit at the pivot is the live carry input.
        low = c ^ b
        border = (PACKET[c][0] << (1+c)) | low
        data = _back(data, 138+7*c, _border(border, 138+7*c), backend)+_bits(low, 1+c)
        data = _prepend(data, _material(63), 504, backend)
        data = _prepend(data, _bits(4946+c, 16), 8, backend)
        data = _prepend(data, _material(608), 4864, backend)
    return data


@dataclass(frozen=True)
class Board:
    row: Row
    script: tuple
    start: int


def seed(commands, q, *, backend="auto"):
    """A finite observation window of Loop.seed."""
    if q not in (0, 1):
        raise ValueError("expected one command bit")
    commands = tuple(commands)
    tape = _tape(commands, backend)
    return Board(Row(tape+_bits(2+q, 2), -len(tape)), commands, 0)


def graft(program, commands, *, backend="auto"):
    """A finite observation window of Code.graft, preserving the upper row."""
    commands = tuple(commands)
    if not commands:
        raise ValueError("a graft needs at least one round")
    tape = _tape(commands, backend)
    t = program.reply-1
    cut = 1-t
    context = packed(cone(program.row, cut, cut+2*t))
    lower = _back(tape, t, _border(context, t), backend)
    upper = cone(program.row, cut, program.row.start+len(program.row.data))
    return Board(Row(lower+upper, cut-len(tape)), commands, t)


class Round(NamedTuple):
    tick: int
    site: int
    count: int
    digit: int
    registers: tuple
    enables: tuple
    carries: tuple
    copy: int
    overflow: int
    command: int


class Trace(NamedTuple):
    answer: tuple | None
    rounds: tuple


def replay(board, *, flip=None):
    """Evolve one packed cone. Flip can name one round's copied carry."""
    if flip is not None and flip not in range(len(board.script)):
        raise ValueError("carry edit outside interval")
    z = packed(board.row.data)
    j = -board.row.start
    t = board.start
    answer = None
    if t:
        bits = bytearray()
        for i in range(t):
            bits.append(48+_bit(z, j-i))
            z ^= (z >> 1) | (z >> 2)
        bits.extend((48+_bit(z, j-t), 48+_bit(evolve(z, 1), j-t-1)))
        answer = first(bits.decode())
        j += 1-t
    records = []
    for i, (c, b) in enumerate(board.script):
        site = board.row.start+j+t
        q = _bit(z, j)
        assert _bit(z, j+1) == 1
        z = evolve(z, 4864)
        j -= 9728
        assert (z >> j) & MASK in PACKET[q]
        assert (z >> (j-16)) & 65535 == 4946+c
        z = evolve(z, 8)
        j -= 16
        digit = _bit(z, j+6) + 2*_bit(z, j+3)
        low = _bit(z, j)
        assert (digit+q, low, _bit(z, j+1)) == (1, c, 1)
        z = evolve(z, 504)
        j -= 1008
        assert (z >> j) & MASK == PACKET[c][q ^ c]
        z = evolve(z, 7)
        regs = (_bit(z, j+261), 1-_bit(z, j+274))
        enables = (_bit(z, j+247), 1-_bit(z, j+262))
        z = evolve(z, 8)
        sums = (_bit(z, j+245), 1-_bit(z, j+258))
        z = evolve(z, 11)
        carries = (_bit(z, j+223), 1-_bit(z, j+252))
        for r in (0, 1):
            assert sums[r]+2*carries[r] == regs[r]+enables[r]
        z = evolve(z, 9)
        k = j+PIVOTS[c]-70
        assert 1-_bit(z, k) == carries[c]
        if i == flip:
            z ^= 1 << k
        copy = 1-_bit(z, k)
        z = evolve(z, 103+7*c)
        j -= 1+c
        command = _bit(z, j)
        assert command == copy ^ c ^ b and _bit(z, j+1) == 1
        records.append(Round(t, site, 2*q+low, digit, regs, enables, carries,
                             copy, sums[1], command))
        t += 5514+7*c
    assert j == 0
    return Trace(answer, tuple(records))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--flip", type=int)
    args = parser.parse_args()
    table = (Instruction("decX", 0, 1), Instruction("halt"))
    job = counter(table, State(0, args.x, 0), 1)
    setup = graft(job, alternating(args.rounds))
    result = replay(setup, flip=args.flip)
    print("First reply", result.answer)
    for record in result.rounds:
        print(record)
