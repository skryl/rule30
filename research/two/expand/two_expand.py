"""Two counters via three strictly expanding updates and one moving mirror.

The local model has a finite alphabet for a fixed program. It is a
reference automaton for a Rule 30 implementation, not Rule 30 itself.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.double.live_grid.double_live_grid import Instruction, State
from research.two.column_machine.two_column_machine import _validate


class Order(NamedTuple):
    kind: str
    yes: int = 0
    no: int = 0


def table(program):
    """The four labels at q are head, move, pop, clear, in that order."""
    _validate(program)
    result = []
    for q, (op, a, b) in enumerate(program):
        head = {"incX": Order("double", 4*a),
                "incY": Order("double", 4*a+1),
                "decX": Order("even", 4*a+2, 4*b+3),
                "decY": Order("triple", 4*a, 4*b+3),
                "halt": Order("halt")}
        result.extend([head[op], Order("even", 4*q, 4*q),
                       Order("triple", 4*q, 4*q), Order("even", 4*q+2, 4*q+2)])
    return tuple(result)


def number(x, y, k=0):
    if min(x, y, k) < 0:
        raise ValueError("negative exponent")
    return 2**x * 3**y * 5**k


def decode(n):
    if n < 1:
        raise ValueError("nonpositive magnitude")
    exponents = []
    for prime in (2, 3, 5):
        e = 0
        while n % prime == 0:
            n //= prime
            e += 1
        exponents.append(e)
    if n != 1:
        raise ValueError("prime outside the encoding")
    return tuple(exponents)


def tick(orders, pc, n):
    """Arithmetic reference only. The cellular rule never calls this."""
    op, a, b = orders[pc]
    if op == "halt":
        return pc, n
    if op == "double":
        return a, 2*n
    if op == "even" and n % 2 == 0:
        return a, 3*(n//2)
    if op == "triple" and n % 3 == 0:
        return a, 5*(n//3)
    return b, 2*n


def control(order, phase):
    """At a return, select a new label and a leftward speed."""
    kind, a, b = order
    if kind == "halt":
        return None
    if kind == "double":
        return a, "slow"
    if kind == "even" and phase//4 % 2 == 0:
        return a, "fast"
    if kind == "triple" and phase//4 % 3 == 0:
        return a, "middle"
    return b, "slow"


# Each word is one full period of leftward unit displacements.
RETURNS = {"slow": (0, 0, 1), "fast": (1,), "middle": (0, 1, 0, 1, 1)}


class Pulse(NamedTuple):
    mode: str
    speed: str = "fast"
    index: int = 0


class Cell(NamedTuple):
    control: tuple = None
    mirror: int = None
    pulse: Pulse = None


BLANK = Cell()


def emit(orders, cell):
    """Each occupied layer independently sends to self or one neighbor."""
    root, wall, pulse = cell
    if wall is not None:
        yield int(wall == 0), 1, (wall+1) % 5
    if root is not None:
        label, phase = root
        if pulse is not None:
            selected = control(orders[label], phase)
            if selected is not None:
                label, speed = selected
                yield 1, 2, Pulse("out", speed)
        yield 0, 0, (label, (phase+1) % 24)
        return
    if pulse is None:
        return
    if pulse.mode == "start" or (pulse.mode == "out" and wall is None):
        yield 1, 2, pulse
        return
    moves = RETURNS[pulse.speed]
    i = pulse.index
    yield -moves[i], 2, Pulse("in", pulse.speed, (i+1) % len(moves))


def evolve(orders, row):
    """One sparse radius-one tick, without an absolute time or geometry."""
    result = {}
    for x, cell in row.items():
        for shift, channel, value in emit(orders, cell):
            dest = result.setdefault(x+shift, [None, None, None])
            if dest[channel] is not None:
                raise ValueError("two signals in one channel")
            dest[channel] = value
    return {x: Cell(*channels) for x, channels in result.items()}


def start(label, magnitude):
    if label < 0 or magnitude < 1:
        raise ValueError("invalid initial state")
    return {0: Cell((label, 0), 0), -4*magnitude: Cell(pulse=Pulse("start"))}


def alarm(orders, row):
    c = row.get(0, BLANK)
    return c.control is not None and c.pulse is not None and orders[c.control[0]].kind == "halt"


def arrivals(program, state, events):
    orders = table(program)
    if not 0 <= state.pc < len(program) or events < 0:
        raise ValueError("invalid label or event count")
    row = start(4*state.pc, number(state.x, state.y))
    t = count = 0
    while count < events:
        if row[0].pulse is not None:
            yield t, row[0].control[0], alarm(orders, row)
            count += 1
            if alarm(orders, row):
                return
        row = evolve(orders, row)
        t += 1


EXAMPLE = (Instruction("decX", 1, 2), Instruction("incY", 0),
           Instruction("decY", 3, 3), Instruction("halt"))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--events", type=int, default=16)
    args = parser.parse_args()
    s = State(0, args.x, args.y)
    print("  tick  label  magnitude  X  Y  spare  alarm")
    for t, pc, stop in arrivals(EXAMPLE, s, args.events):
        x, y, k = decode(t//4)
        print(f"{t:6d} {pc:6d} {t//4:10d} {x:2d} {y:2d} {k:6d} {int(stop):6d}")
