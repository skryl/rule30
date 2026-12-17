"""Stationary Rule 30 recognition by exhaustive two-counter path checks."""

from itertools import product
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.two_feedback.cross.two_feedback_cross import ACTIONS, cost, seed
from research.two_feedback.parity.two_feedback_parity import DETECTOR


MOVES = ("incX", "incY", "decX", "zeroX", "decY", "zeroY", "wait")
JOIN = (2, 3)
FINISH = (0, 1, 2, 0)


def read(program, x, y, atom):
    """A query reads one table flag or a threshold of one input."""
    if x < 0 or y < 0:
        raise ValueError("negative register")
    kind = atom[0]
    if kind == "one":
        return True
    if kind in ("first", "second"):
        return ((x if kind == "first" else y)+atom[1] > 0) == atom[2]
    op, yes, no = program[atom[1]]
    if kind == "terminal":
        return op == "halt"
    if kind != "entry":
        raise ValueError("unknown atom")
    _, q, move, dest = atom
    if move == "wait":
        return op == "halt" and q == dest
    if move in ("zeroX", "zeroY"):
        return op == "dec"+move[-1] and no == dest
    return op == move and yes == dest


def flag(place, move):
    _, dx, dy = place
    if move in ("decX", "zeroX"):
        return "first", dx, move == "decX"
    if move in ("decY", "zeroY"):
        return "second", dy, move == "decY"
    return "one",


def shift(place, edge):
    _, dx, dy = place
    move, dest = edge
    return (dest, dx+(move == "incX")-(move == "decX"),
            dy+(move == "incY")-(move == "decY"))


def draft(pc, path):
    """Construct a clause without access to the program or either input."""
    place = pc, 0, 0
    for move, dest in path:
        yield "entry", place[0], move, dest
        yield flag(place, move)
        place = shift(place, (move, dest))
    yield "terminal", place[0]


def paths(labels, horizon):
    if labels < 1 or horizon < 0:
        raise ValueError("expected a positive label count and nonnegative horizon")
    return product(product(MOVES, range(labels)), repeat=horizon)


def commands(program, state, horizon):
    pc, x, y = state
    if not 0 <= pc < len(program):
        raise ValueError("invalid start")
    for path in paths(len(program), horizon):
        for atom in draft(pc, path):
            yield from (0, int(not read(program, x, y, atom)), 0, 0)
        yield from JOIN
    yield from FINISH


def evaluate(word, flip=None):
    """Execute the finite gate maps, optionally editing at a command boundary."""
    level, elapsed = 2, 0
    for q in word:
        if elapsed == flip:
            if q == 3:
                raise ValueError("dense opcode at edit point")
            level ^= 2
        level = ACTIONS[q][level]
        elapsed += 1+(q == 3)
    return level


def duration(labels, horizon):
    return (8*horizon+7)*(7*labels)**horizon+4


class Geometry(NamedTuple):
    start: int
    width: int
    deadline: int


def uniform_geometry(labels, horizon):
    """Conservative Lean choice. The compact seed can be much smaller."""
    n = duration(labels, horizon)
    extent = 42*n+15+85720*n
    return Geometry(-66*extent, 72*extent+102, 13*extent+4)


def install(program, state, horizon):
    word = tuple(commands(program, state, horizon))
    assert cost(word) == duration(len(program), horizon)
    return seed(word, 2)


def boundary(row, horizon, path_index, checks):
    """Tick and site for a single live intervention after checks tests."""
    k = (len(row.data)-102)//72
    if path_index < 0 or not 0 <= checks <= 2*horizon+1:
        raise ValueError("invalid clause or check count")
    n = (8*horizon+7)*path_index+4*checks
    if 42*n >= k:
        raise ValueError("edit past the end of the board")
    return 546*n+1, 6*k-252*n+72


def probe(row, point, *, flip=False, backend="auto"):
    """Sample the raw latch bit and the stationary detector at its deadline."""
    deadline = 13*((len(row.data)-102)//72)+4
    windows = [(*point, 1), (deadline, -64, 137)]
    _, (bit, detector) = sample(row, windows, backend, flip=point if flip else None)
    return int(bit), int(detector[::-1], 2) == DETECTOR
