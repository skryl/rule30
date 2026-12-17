#!/usr/bin/env python3
"""A real arithmetic borrow executing a stationary three-state instruction."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.double_relay.guard.double_relay_guard import _back, _bits, _border
from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.dispatch_loop.double_tape_dispatch_loop import _material, _prepend
from research.double_tape.socket_add.double_tape_socket_add import HANDOFF, install
from research.double_tape.station.double_tape_station import TEST, depth
from research.double_tape.three.double_tape_three import EDGE, PERIOD, tape
from research.double_tape.three_sync.double_tape_three_sync import CYCLE, detector, opcode
from research.general.orbits.orbits import cone
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row


def code(p, pc):
    """At −1 select a swap. At −8 and −7 select PC 1 and 2 respectively."""
    if p not in (0, 1) or pc not in (0, 1, 2):
        raise ValueError("expected an opcode bit and a trit")
    return 56225-32768*(not p)-256*(pc == 1)-512*(pc == 2)


def step(p, pc, enable):
    if not enable:
        return pc
    return (0, 2, 1)[pc] if p else (pc+1) % 3


@dataclass(frozen=True)
class Board:
    row: Row
    contact: int
    depth: int
    program: tuple

    @property
    def instruction(self):
        return self.contact+8*self.depth

    @property
    def date(self):
        return self.instruction+PERIOD

    @property
    def wire(self):
        """Physical site of the geometric zero signal at tick 5911."""
        if self.contact == 0:
            raise ValueError("guarded input without arithmetic")
        return 15+self.contact-HANDOFF+8*self.depth

    @property
    def last(self):
        return self.date+CYCLE*len(self.program)+PERIOD-1


@lru_cache(maxsize=12)
def _base(program, backend):
    # This many cells suffice through the final delimiter and 403
    # subsequent ticks of the terminating script. Higher trit data
    # are created by the arithmetic bit, not by this inverse.
    keys = tuple(k for f in program for k in opcode(f))+(0, 1)
    data = tape(keys, backend)
    return _back(data, PERIOD, EDGE, backend)+_stock(-406, 390)


def _script(program):
    return tuple(tuple(f) for f in program)


def packet(p, pc, program, *, backend="auto"):
    """The full common lower half through the instruction, before packet arrival."""
    return _base(_script(program), backend)+_bits(code(p, pc), 16)


@lru_cache(maxsize=8)
def _arm(d, p, pc, program, backend):
    return _prepend(packet(p, pc, program, backend=backend), _material(d), 8*d, backend)


def guarded(enable, p, pc, program=(), *, tail="", backend="auto"):
    """Read an arbitrary single guarded bit into a ternary continuation."""
    if enable not in (0, 1):
        raise ValueError("expected a bit")
    maps = _script(program)
    lower = _arm(83, p, pc, maps, backend)
    return Board(Row(lower+_bits(2+enable, 2)+tail, 664-len(lower)), 0, 83, maps)


@lru_cache(maxsize=8)
def _lower(a, k, d, p, pc, maps, backend):
    x = install(4**(k+1)-1-a, 0, k)
    t = HANDOFF+8*k
    edge = _border(packed(cone(x.unmarked, x.floor, x.floor+2*t)), t)
    return _back(_arm(d, p, pc, maps, backend), t, edge, backend)


def joint(a, n, p, pc, program=(), *, k=None, short=False, backend="auto"):
    """Execute a guarded instruction at opening zero of the joint arithmetic."""
    _natural(a, n)
    if k is None:
        k = max(0, (a.bit_length()-1)//2)
    _natural(k)
    if a >= 4**(k+1):
        raise ValueError("operand exceeds the chosen width")
    t = HANDOFF+8*k
    d = 83 if short else depth(t)
    maps = _script(program)
    lower = _lower(a, k, d, p, pc, maps, backend)
    x = install(4**(k+1)-1-a, n, k)
    last = t+8*d+2*PERIOD+CYCLE*len(maps)-1
    upper = x.prefix(19+last+t+x.floor-8*d)
    data = lower+cone(upper, x.floor, upper.start+len(upper.data))
    return Board(Row(data, 8*d-t-len(lower), right=upper.right), t, d, maps)


class Report(NamedTuple):
    wire: int | None
    guard: tuple[int, int]
    pins: tuple[int, int, int, int]
    states: tuple[int, ...]
    hits: tuple[tuple[int, int], ...]


def observe(board, *, flip=None):
    """Scan all three full alarm words on all ticks. Read before the optional edit."""
    first, last = -407-board.last, board.last
    assert first == board.row.start
    if flip is not None:
        t, j = flip
        if not 0 <= t <= last or not first <= j-t <= last+19:
            raise ValueError("edit outside the simulated cone")
    z = packed(cone(board.row, first, last+20))
    targets = [(packed(detector(s)), (1 << len(detector(s)))-1) for s in range(3)]
    states, hits = [], []
    wire = None
    for t in range(last+1):
        i = -first-t
        window = z >> (i-407)
        for s, (target, mask) in enumerate(targets):
            if window & mask == target:
                hits.append((t, s))
        if board.contact and t == TEST:
            wire = (z >> (i+board.wire)) & 1
        if t == board.contact:
            guard = tuple((z >> (i+8*board.depth+j)) & 1 for j in (0, 1))
        if t == board.instruction:
            pins = tuple((z >> (i+j)) & 1 for j in (-8, -7, -1, 0))
        if t >= board.date and (t-board.date) % CYCLE == 0:
            states.append(1+((z >> (i+7)) & 1) if (z >> (i-2)) & 1 else 0)
        if flip is not None and t == flip[0]:
            z ^= 1 << (i+flip[1])
        z ^= (z >> 1) | (z >> 2)
    return Report(wire, guard, pins, tuple(states), tuple(hits))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("op", type=int, choices=(0, 1))
    parser.add_argument("pc", type=int, choices=range(3))
    parser.add_argument("program", nargs="*", help="three digits per ternary map")
    parser.add_argument("--short", action="store_true")
    parser.add_argument("--edit", action="store_true")
    args = parser.parse_args()
    x = joint(args.a, args.n, args.op, args.pc,
              [tuple(map(int, f)) for f in args.program], short=args.short)
    print(observe(x, flip=(TEST, x.wire) if args.edit else None))


if __name__ == "__main__":
    main()
