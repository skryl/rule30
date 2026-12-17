#!/usr/bin/env python3
"""Every-tick contiguous Rule 30 detector on a recurrent physical carry."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.double_relay.guard.double_relay_guard import _back, _bits, _border
from research.double_tape.overview.double_tape import _natural
from research.double_tape.dispatch.double_tape_dispatch import Instruction, PACKET, State, counter
from research.double_tape.dispatch_loop.double_tape_dispatch_loop import _material, _prepend
from research.double_tape.dispatch_ring.double_tape_dispatch_ring import EAST
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.two.five_rearm.two_five_rearm import compile_program

PERIOD = 91639
WEST = 14000+PERIOD-1
DELAY = 6703
RETURNS = 14
SENSOR = -14000


def _turn(data, backend):
    data = compile_program([EAST]*RETURNS, data, backend)
    data = _back(data, DELAY, "0", backend)+"0"*(2*DELAY)
    data = _back(data, 138, _border(PACKET[0][0] << 1, 138), backend)+"0"
    data = _prepend(data, _material(63), 504, backend)
    data = _prepend(data, _bits(4946, 16), 8, backend)
    return _prepend(data, _material(83), 664, backend)


@lru_cache(maxsize=4)
def tape(cycles, backend="auto"):
    """Exactly enough of the infinite controller for the last detector cone."""
    _natural(cycles)
    data = _turn("", backend)[-(WEST-PERIOD):]
    for _ in range(cycles+1):
        data = _turn(data, backend)
    assert len(data) == WEST+cycles*PERIOD
    return data


def pattern(backend="auto"):
    return tape(0, backend)+"11"


@dataclass(frozen=True)
class Installation:
    row: Row
    arrival: int
    cycles: int

    @property
    def through(self):
        return self.arrival+self.cycles*PERIOD

    def edit(self, index):
        if index not in range(self.cycles):
            raise ValueError("carry change outside observed interval")
        return (self.arrival+index*PERIOD+1211, -936)


def install(program, cycles, *, backend="auto"):
    """Build the observation cone without consulting the source result."""
    body = tape(cycles, backend)
    t = program.reply-1
    # Shift the Dispatch row by +1 before installing the controller.
    cut = 1-t
    context = packed(cone(program.row, cut, cut+2*t))
    lower = _back(body, t, _border(context, t), backend)
    upper = cone(program.row, cut, program.row.start+len(program.row.data))
    return Installation(Row(lower+upper, -t-len(body)), t, cycles)


class Trace(NamedTuple):
    checkpoints: tuple
    carries: tuple
    hits: tuple


def replay(board, *, flip=None, backend="auto"):
    """Test every tick and read the physical checkpoint and register bits.

    The 32-cell subword is a necessary filter. Every surviving date
    is checked against all 105640 cells. An edit follows the raw reading.
    """
    word = pattern(backend)
    edit = None if flip is None else board.edit(flip)
    test = word[WEST+SENSOR:WEST+SENSOR+32]
    _, windows = sample(board.row, ((t, SENSOR, len(test)) for t in range(board.through+1)),
                        backend, flip=edit)
    candidates = [t for t, w in enumerate(windows) if w == test]
    windows = [(t, -WEST, len(word)) for t in candidates]
    for n in range(board.cycles):
        t = board.arrival+n*PERIOD
        windows.extend(((t, 0, 2), (t+1211, -936, 1), (t+1314, SENSOR, 2),
                        (t+1314, -1039, 2)))
        t += 1314+DELAY
        j = -1039-DELAY
        for _ in range(RETURNS):
            windows.append((t, j, 2))
            t += EAST.ticks
            j += EAST.ticks-EAST.cells
        assert (t, j) == (board.arrival+(n+1)*PERIOD, 0)
    windows.append((board.through, 0, 2))
    windows.sort()
    _, data = sample(board.row, windows, backend, flip=edit)
    raw = dict(zip(windows, data))
    hits = tuple(t for t in candidates if raw[t, -WEST, len(word)] == word)
    carries, commands = [], []
    for n in range(board.cycles+1):
        t = board.arrival+n*PERIOD
        start = raw[t, 0, 2]
        assert start[1] == "1"
        commands.append(int(start[0]))
        assert (t in hits) == bool(commands[-1])
        if n == board.cycles:
            break
        bit = int(raw[t+1211, -936, 1])
        carries.append(bit)
        assert bit == 1-commands[-1]
        value = commands[-1] ^ (flip == n)
        assert raw[t+1314, SENSOR, 2] == "00"
        assert raw[t+1314, -1039, 2] == str(value)+"1"
        t += 1314+DELAY
        j = -1039-DELAY
        for _ in range(RETURNS):
            assert raw[t, j, 2] == str(value)+"1"
            t += EAST.ticks
            j += EAST.ticks-EAST.cells
            value ^= 1
        assert raw[t, j, 2] == str(value)+"1"
    return Trace(tuple(commands), tuple(carries), hits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--cycles", type=int, default=2)
    parser.add_argument("--flip", type=int)
    args = parser.parse_args()
    table = (Instruction("decX", 0, 1), Instruction("halt"))
    job = counter(table, State(0, args.x, 0), 1)
    board = install(job, args.cycles)
    print("Observed ticks", 0, board.through)
    print(replay(board, flip=args.flip))
