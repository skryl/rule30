"""Two-instruction arithmetic on a persistent physical parity register."""
from functools import lru_cache

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.double.live_paths.double_live_paths import read
from research.two.barrington.two_barrington import script
from research.two.column_machine.two_column_machine import _validate
from research.two_feedback.five.two_feedback_five import SLOTS
from research.two_reach.overview.two_reach import ONE, ZERO, adjacent, some_true, trim
from research.two_reach.overview.two_reach_local import midpoints
from research.two_reach.register.two_reach_register import instruction, replay


LOOP = (I("decX", 1, 2), I("incY", 0), I("incX", 0))
GROW = (I("decX", 1, 2), I("incY", 0), I("incX", 3),
        I("decY", 4, 5), I("incX", 3), I("incY", 0))
ID = (0, 1, 2, 3)
FLIP = (1, 0, 3, 2)


def low(s):
    return s.x % 2 + 2*(s.y % 2)


def tag(s):
    return 4*s.pc + (s.x >= 2) + 2*(s.y >= 2)


def toy(k, r):
    return State(k//4, 2*(k % 2) + r % 2, 2*((k//2) % 2) + r//2)


def update(program, k, r):
    """One fixed local table entry, independent of inputs and the true branch."""
    return low(toy(k, r).step(program).step(program))


def formula(labels, pc, i, k):
    """An endpoint label and two comparisons at depth 2*i."""
    if pc not in range(labels) or k not in range(4*labels) or i < 0:
        raise ValueError("invalid label, field or step")

    @lru_cache(maxsize=None)
    def go(n, a, z):
        if n == 0:
            return ONE if a == z else ZERO
        if n == 1:
            return adjacent(a, z)
        j = n//2
        return some_true(("both", go(j, a, b), go(n-j, b, z))
                         for b in midpoints(labels, a, j, n-j, z))

    def clause(z):
        if z[0] != k//4:
            return ZERO
        x = "atom", ("first", z[1]-1, bool(k & 1))
        y = "atom", ("second", z[2]-1, bool(k & 2))
        return "both", go(2*i, a, z), ("both", x, y)

    a = pc, 0, 0
    f = trim(some_true(clause(z) for z in midpoints(labels, a, 2*i, 0, None)))
    go.cache_clear()
    return f


def block(program, state, i):
    """Each slot contains the guard twice. No answer enters the tape compiler."""
    _validate(program)
    for k in range(4*len(program)):
        f = formula(len(program), state.pc, i, k)
        bits = (int(read(program, state.x, state.y, pin[1])) if isinstance(pin, tuple) else pin
                for pin in script(f))
        test = tuple(v for bit in bits for v in SLOTS[bit])
        yield instruction(test, ID, FLIP)
        targets = tuple(update(program, k, r) for r in FLIP)
        yield instruction(test, ID, targets)


def extend(s, u, v):
    return State(v.pc, s.x+v.x-u.x, s.y+v.y-u.y)


def observe(program, state, registers):
    """Integrate signed changes from raw samples, without testing current counters."""
    width = 8*len(program)
    if not registers or (len(registers)-1) % width:
        raise ValueError("incomplete pair")
    states = [state]
    for j in range(0, len(registers)-1, width):
        pulses = [k for k in range(4*len(program))
                  if (registers[j+2*k] ^ registers[j+2*k+1]) & 1]
        if len(pulses) != 1:
            raise ValueError("expected one pulse per pair")
        u = toy(pulses[0], registers[j])
        v = u.step(program)
        w = v.step(program)
        if low(w) != registers[j+width]:
            raise ValueError("parity output mismatch")
        states.extend((extend(states[-1], u, v), extend(states[-1], u, w)))
    return tuple(states)


def raw(program, state, pairs=1, edit=None, backend="auto"):
    if pairs < 0 or min(state.x, state.y) < 0:
        raise ValueError("negative pair count or input")
    words = tuple(v for i in range(pairs) for v in block(program, state, i))
    switch = None if edit is None else 8*len(program)*edit
    return replay(words, low(state), switch, backend)
