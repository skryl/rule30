#!/usr/bin/env python3
"""Both circulating carries are physical observations at site zero."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.double_relay.guard.double_relay_guard import _back, _bits, _border
from research.double_tape.overview.double_tape import _natural
from research.double_tape.dispatch.double_tape_dispatch import Instruction, PACKET, PIVOTS, State, counter
from research.double_tape.dispatch_loop.double_tape_dispatch_loop import _material, _prepend
from research.double_tape.wave.double_tape_wave import first
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row
from research.two.five_rearm.two_five_rearm import Command, compile_program

EAST = Command(0, 0, 0)
DURATION = (13340, 13327)
CENTER = (936, 923)


def certificates():
    """Track the exact number of known cells through every update."""
    for q, pivot in enumerate(PIVOTS):
        for phase in range(2):
            n = 1
            for i in range(83):
                if n == pivot:
                    assert i == (66, 78)[q]
                    n += 1
                z = 4882 | (PACKET[q][phase ^ (i % 2)] << 16)
                n += 16
                for _ in range(8):
                    n -= 2-((z >> (n-1)) & 1)
                    z = evolve(z, 1)
                n = min(305, n)
            assert n == 305


def _move(data, wait, backend):
    data = compile_program([EAST, EAST], data, backend)
    return _back(data, wait, "0", backend)+"0"*(2*wait)


@lru_cache(maxsize=4)
def tape(rounds, backend="auto"):
    """Finite suffix of the single infinite Ring.entry program."""
    _natural(rounds)
    data = ""
    for i in reversed(range(rounds)):
        c = i % 2
        data = _move(data, 80-20*c, backend)
        w = 1+c
        t = 138+7*c
        data = _back(data, t, _border(PACKET[c][0] << w, t), backend)+"0"*w
        data = _prepend(data, _material(63), 504, backend)
        data = _prepend(data, _bits(4946+c, 16), 8, backend)
        data = _prepend(data, _material(83), 664, backend)
    return _move(data, 171, backend)


@dataclass(frozen=True)
class Installation:
    row: Row
    reply: int
    rounds: int

    def tick(self, i):
        """Physical date of a read at site zero."""
        return self.reply+13327+26667*(i//2)+13340*(i % 2)


def install(program, rounds, *, backend="auto"):
    body = tape(rounds, backend)
    t = program.reply-1
    cut = 1-t
    context = packed(cone(program.row, cut, cut+2*t))
    lower = _back(body, t, _border(context, t), backend)
    upper = cone(program.row, cut, program.row.start+len(program.row.data))
    return Installation(Row(lower+upper, cut-len(body)), t+1, rounds)


class Reading(NamedTuple):
    tick: int
    count: int
    digit: int
    overflow: int
    site_zero: int
    guard_output: int


class Trace(NamedTuple):
    reply: tuple
    readings: tuple


def replay(board, *, flip=None, backend="auto"):
    """Check one light cone, including intermediate guards and digit writes.

    Optional flip=i changes only site zero immediately after reading
    the ith copy. All later readings include the effect of this change.
    """
    if flip is not None and flip not in range(board.rounds):
        raise ValueError("carry edit outside interval")
    windows = [(t, 0, 1) for t in range(board.reply+1)]
    t = board.reply+12116
    for i in range(board.rounds):
        c = i % 2
        j = CENTER[c]
        assert t+1211 == board.tick(i)
        windows.extend(((t, j, 2), (t+672, j-672, 7), (t+1191, j-903, 1),
                        (t+1211, 0, 1)))
        u, a = t+1314+7*c, j-1039+6*c
        windows.append((u, a, 2))
        u, a = u+80-20*c, a-80+20*c
        for _ in range(2):
            windows.append((u, a, 2))
            u += EAST.ticks
            a += EAST.ticks-EAST.cells
        windows.append((u, a, 2))
        t += DURATION[c]
        assert (u, a) == (t, CENTER[1-c])
    edit = None if flip is None else (board.tick(flip), 0)
    _, data = sample(board.row, windows, backend, flip=edit)
    answer = first("".join(data[:board.reply+1]))
    if answer is None or answer[0] != board.reply:
        raise AssertionError("missing first stationary reply")
    cells = iter(packed(z) for z in data[board.reply+1:])
    records = []
    for i in range(board.rounds):
        c = i % 2
        start, paid, z, bit, out, first_leg, second_leg, end = (next(cells) for _ in range(8))
        q = start & 1
        assert start == 2+q and paid & 3 == 2+c
        digit = (paid >> 6) + 2*((paid >> 3) & 1)
        assert digit+q == 1
        assert 1-z == c & q
        assert bit == 1 ^ q ^ c
        assert out == 2+(1 ^ bit ^ (i == flip))
        assert first_leg == out == end and second_leg == out ^ 1
        records.append(Reading(board.tick(i), 2*q+c, digit, 1-z, bit, out & 1))
    return Trace(answer, tuple(records))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--flip", type=int)
    args = parser.parse_args()
    table = (Instruction("decX", 0, 1), Instruction("halt"))
    job = counter(table, State(0, args.x, 0), 1)
    board = install(job, args.rounds)
    result = replay(board, flip=args.flip)
    print("First reply", result.reply)
    for reading in result.readings:
        print(reading)
