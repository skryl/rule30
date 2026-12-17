#!/usr/bin/env python3
"""A guarded recurrent octet reader with two stationary Rule 30 alarms."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.double_relay.guard.double_relay_guard import _back, _bits, _border
from research.double_tape.overview.double_tape import _natural
from research.double_tape.beacon.double_tape_beacon import EAST, RETURNS, SENSOR
from research.double_tape.dispatch.double_tape_dispatch import Instruction, PACKET, State, counter
from research.double_tape.dispatch_loop.double_tape_dispatch_loop import _material, _prepend
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row
from research.two.five_rearm.two_five_rearm import compile_program

PERIOD = 91673
WEST = -SENSOR+PERIOD-1
DELAY = 6681
PORT = 22
OCTET = PORT+9
PROBE = PERIOD-56
MASK = 0x5453544354575646545354435457565654535443545756465457544354575457
GATE = 3239086350298287411
GUARD = 13515


def accept(word):
    if not isinstance(word, int) or not 0 <= word < 256:
        raise ValueError("expected exactly one byte")
    return (MASK >> word) & 1


def pivot(word):
    """One of the first four sites always changes the decision."""
    return next(i for i in range(4) if accept(word ^ (1 << i)) != accept(word))


def certificates():
    """Reconstruct both fixed words, all low border pairs and the truth mask."""
    def exact(z, width, ticks):
        trace = []
        for _ in range(ticks):
            assert width >= 2
            trace.append(z & 3)
            width -= 2-((z >> (width-1)) & 1)
            z = evolve(z, 1)
        return trace, width, z

    a, n, z = exact(GATE | (2 << 63), 65, 46)
    assert n >= 1 and z & 1 == 0
    assert a == exact(GATE | (3 << 63), 65, 46)[0]
    a, n, z = exact(GUARD, 16, 10)
    b, m, y = exact(GUARD | (1 << 15), 16, 10)
    assert a == b and min(n, m) >= 2 and z & 3 == 2 and y & 3 == 3
    for q, high in enumerate((912783, 650639)):
        _, n, z = exact(3210 | (3 << 16) | (high << 18), 38, 20)
        assert n >= 9 and z & 511 == (238, 259)[q]
    for v in range(256):
        _, n, z = exact(GATE | ((259 | (v << 9)) << 63), 80, 46)
        assert n >= 1 and z & 1 == accept(v)
        assert accept(v ^ (1 << pivot(v))) == 1-accept(v)


def _turn(data, backend):
    data = _back(data, 10, _border(GUARD, 10), backend)+_bits(GUARD, 15)
    data = _back(data, 46, _border(GATE | (2 << 63), 46), backend)+_bits(GATE, 63)
    data = compile_program([EAST]*RETURNS, data, backend)
    data = _back(data, DELAY, "0", backend)+"0"*(2*DELAY)
    data = _back(data, 138, _border(PACKET[0][0] << 1, 138), backend)+"0"
    data = _prepend(data, _material(63), 504, backend)
    data = _prepend(data, _bits(4946, 16), 8, backend)
    return _prepend(data, _material(83), 664, backend)


@lru_cache(maxsize=4)
def tape(cycles, backend="auto"):
    """The finite suffix fixing all observations through the last checkpoint."""
    _natural(cycles)
    data = _turn("", backend)[-(WEST-PERIOD):]
    for _ in range(cycles+1):
        data = _turn(data, backend)
    assert len(data) == WEST+cycles*PERIOD
    return data


@dataclass(frozen=True)
class Installation:
    row: Row
    arrival: int
    cycles: int

    @property
    def through(self):
        return self.arrival+self.cycles*PERIOD

    def edit(self, n, word):
        if n not in range(self.cycles):
            raise ValueError("probe outside observed interval")
        return self.arrival+PERIOD*n+PROBE, OCTET+pivot(word)


def install(program, cycles, *, exterior=None, backend="auto"):
    """The initial row beyond T+1 can be freely replaced by a finite exterior."""
    body = tape(cycles, backend)
    t = program.reply-1
    cut = 1-t
    context = packed(cone(program.row, cut, cut+2*t))
    lower = _back(body, t, _border(context, t), backend)
    if exterior is None:
        upper = cone(program.row, cut, program.row.start+len(program.row.data))
    else:
        if set(exterior)-set("01"):
            raise ValueError("expected binary exterior starting at T+2")
        upper = cone(program.row, cut, t+3)+exterior
    return Installation(Row(lower+upper, -t-len(body)), t, cycles)


class Trace(NamedTuple):
    checkpoints: tuple
    readings: tuple
    active: tuple
    stopped: tuple


def replay(board, *, change=None, backend="auto"):
    """Every tick gets a necessary subword test, followed by full comparisons.

    A change=(round, original byte) chooses a single pivotal cell. The
    actual byte is measured before making the edit in the same trajectory.
    """
    lower = tape(0, backend)
    edit = None if change is None else board.edit(*change)
    test = lower[WEST+SENSOR:WEST+SENSOR+32]
    _, words = sample(board.row, ((t, SENSOR, len(test)) for t in range(board.through+1)),
                      backend, flip=edit)
    candidates = [t for t, w in enumerate(words) if w == test]
    windows = [(t, -WEST, WEST+2) for t in candidates]
    for n in range(board.cycles):
        t = board.arrival+n*PERIOD
        windows.extend(((t, 0, 2), (t+1211, -936, 1), (t+1314, SENSOR, 2),
                        (t+PROBE, PORT, 17), (t+PERIOD-10, 5, 1)))
    windows.append((board.through, 0, 2))
    windows.sort()
    _, data = sample(board.row, windows, backend, flip=edit)
    raw = dict(zip(windows, data))
    hits = tuple(tuple(t for t in candidates if raw[t, -WEST, WEST+2] == lower+q+"1")
                 for q in ("0", "1"))
    commands, readings = [], []
    for n in range(board.cycles+1):
        t = board.arrival+n*PERIOD
        start = raw[t, 0, 2]
        assert start[1] == "1"
        q = int(start[0])
        commands.append(q)
        if n == board.cycles:
            break
        assert raw[t+1211, -936, 1] == str(1-q)
        assert raw[t+1314, SENSOR, 2] == "00"
        cells = raw[t+PROBE, PORT, 17]
        assert packed(cells[:9]) == (238, 259)[q]
        word = packed(cells[9:])
        readings.append(word)
        if change is not None and n == change[0]:
            if word != change[1]:
                raise ValueError("the supplied reading does not match the unedited byte")
            word ^= 1 << pivot(word)
        value = q & accept(word)
        assert raw[t+PERIOD-10, 5, 1] == str(value)
        assert raw[t+PERIOD, 0, 2] == str(value)+"1"
    for q in range(2):
        assert hits[q] == tuple(board.arrival+n*PERIOD for n, bit in enumerate(commands) if bit == q)
    return Trace(tuple(commands), tuple(readings), hits[1], hits[0])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--cycles", type=int, default=2)
    parser.add_argument("--exterior", help="binary string beginning at arrival+2")
    parser.add_argument("--edit", type=int, help="index of a probe to change")
    args = parser.parse_args()
    table = (Instruction("decX", 0, 1), Instruction("halt"))
    job = counter(table, State(0, args.x, 0), 1)
    board = install(job, args.cycles, exterior=args.exterior)
    print("Observed ticks", 0, board.through)
    result = replay(board)
    print(result)
    if args.edit is not None:
        print(replay(board, change=(args.edit, result.readings[args.edit])))
