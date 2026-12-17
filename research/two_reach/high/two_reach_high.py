"""Threshold feedback in a physical Rule 30 register."""

from functools import lru_cache

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two_reach.dwell.two_reach_dwell import patch as dwell


TABLE = (I("decX", 1, 2), I("incX", 3), I("decY", 3, 3),
         I("decY", 4, 5), I("incY", 0), I("incX", 0))


def bucket(t, n):
    """Residual input to one mask, excluding the stored threshold flag."""
    if t <= n:
        return min(n-t, 2)
    if n < 2:
        return n
    return 3 if n+1 == t else 4 if n+2 == t else 2


def lift(t, c, high):
    if high:
        return t+c
    return (t-1 if c == 3 else t-2 if c == 4 else c)


def code(t, s):
    return int(s.x >= t)+2*int(s.y >= t)


def tag(t, s):
    return 25*s.pc + 5*bucket(t, s.x)+bucket(t, s.y)


def toy(t, j, r):
    return State(j//25, lift(t, j//5 % 5, r & 1), lift(t, j % 5, r & 2))


def update(t, program, j, r):
    return code(t, toy(t, j, r).step(program).step(program))


def commands(t, d):
    """One unary displacement d. Offsets depend only on the threshold t."""
    if t < 1 or d < 0:
        raise ValueError("expected positive threshold and nonnegative displacement")
    first = 20*d
    last = first+40*(t-1)+10
    return tuple(int(j in (first, last, last+5)) for j in range(last+6))


@lru_cache(maxsize=4)
def install(t, d):
    """Exact infinite row with period-12238 left tail and zero right tail."""
    x = dwell(commands(t, d))
    return Row(x.data[:-8]+f"{PACKETS[3]:08b}"[::-1], x.start, x.left, x.right)


def trace(t, d, pairs, *, edit_x=None, edit_y=False, backend="auto"):
    """Uninterrupted orbit, reporting the two raw threshold bits at every pair."""
    if pairs < 0 or (edit_x is not None and edit_y):
        raise ValueError("supply a nonnegative endpoint and at most one comparison edit")
    row = install(t, d)
    flip = None
    if edit_x is not None:
        if not 0 <= edit_x <= 2*d:
            raise ValueError("edit before the Y drop")
        flip = (390*edit_x, -180*edit_x+7)
    if edit_y:
        j = 2*d + 4*(t-1)+1
        flip = (390*j, -180*j+4)
    _, raw = sample(row, ((390*i, -180*i, 8) for i in range(pairs+1)),
                    backend, flip=flip)
    return tuple((int(w[7]), int(w[4])) for w in raw)
