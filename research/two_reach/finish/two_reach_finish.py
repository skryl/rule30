"""Two-instruction terminal decision and guarded continuation on a physical packet."""
from functools import lru_cache

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.double.live_paths.double_live_paths import read
from research.general.orbits.orbits import sample
from research.two.barrington.two_barrington import count, script
from research.two.column_machine.two_column_machine import _validate
from research.two_feedback.five.two_feedback_five import PACKETS, SLOTS
from research.two.five_maps.two_five_maps import codes, compile_map
from research.two_reach.overview.two_reach import ONE, ZERO, adjacent, some_true, trim
from research.two_reach.high.two_reach_high import code, toy
from research.two_reach.overview.two_reach_local import midpoints
from research.two_reach.register.two_reach_register import library, patch


SELECT = (I("decX", 1, 2), I("incY", 0), I("halt"))
TRANSMIT = tuple(codes(compile_map((0, 2, 2, 2, 2))))


def clause(t, j, side, delta):
    """Constant-size residual predicate, independent of the live high bit."""
    def f(a):
        return "atom", (side, delta+1-max(a, 0), True)

    def eq(a):
        return "both", f(a), ("neg", f(a+1))

    def either(u, v):
        return "neg", ("both", ("neg", u), ("neg", v))

    if j == 0:
        return either(eq(0), eq(t))
    if j == 1:
        return either(("both", eq(1), ("neg", f(t))), eq(t+1))
    if j == 2:
        return either(("both", f(2), ("neg", f(t-2))), f(t+2))
    if j == 3:
        return "both", f(2), ("both", f(t-1), ("neg", f(t)))
    if j == 4:
        return "both", f(2), ("both", f(t-2), ("neg", f(t-1)))
    return ZERO


def formula(t, labels, pc, i, j):
    """A balanced path predicate followed by the endpoint class test."""
    if pc not in range(labels) or j not in range(25*labels) or min(t, i) < 0:
        raise ValueError("invalid threshold, entry, pair index or class")

    @lru_cache(maxsize=None)
    def go(n, a, z):
        if n == 0:
            return ONE if a == z else ZERO
        if n == 1:
            return adjacent(a, z)
        k = n//2
        return some_true(("both", go(k, a, b), go(n-k, b, z))
                         for b in midpoints(labels, a, k, n-k, z))

    def endpoint(z):
        if z[0] != j//25:
            return ZERO
        x = clause(t, j//5 % 5, "first", z[1])
        y = clause(t, j % 5, "second", z[2])
        return "both", go(2*i, a, z), ("both", x, y)

    a = pc, 0, 0
    f = trim(some_true(endpoint(z) for z in midpoints(labels, a, 2*i, 0, None)))
    go.cache_clear()
    return f


def targets(t, program, j, last=None, accept=()):
    """Compile all four responses from the table alone."""
    for r in range(4):
        q, x, y = toy(t, j, r)
        u = State(q, max(x, 0), max(y, 0))
        for _ in range(2 if last is None else last):
            u = u.step(program)
        yield code(t, u) if last is None else int(u.pc not in accept)


def gate(query, layer):
    """A miss preserves the register, so three copies of the test suffice."""
    query = tuple(query)
    for i, f in enumerate(library()[tuple(layer)]):
        if i:
            yield from query
        yield from codes(compile_map(f))


def turns(t, labels, pc, n):
    """Exact duration in 13-tick turns, without compiling the tape."""
    if min(n, t) < 0:
        raise ValueError("expected a natural threshold and horizon")
    return 10+sum(40+9*(count(formula(t, labels, pc, i, j))-1)
                  for i in range(max(0, n-1)//2+1) for j in range(25*labels))


def program(t, table, state, n, accept):
    """Stream the full compiler. Even short horizons can be impractically large."""
    _validate(table)
    if min(t, n, state.x, state.y) < 0:
        raise ValueError("expected natural arguments")
    accept = frozenset(accept)
    earlier = max(0, n-1)//2
    for i in range(earlier+1):
        last = n-2*i if i == earlier else None
        for j in range(25*len(table)):
            f = formula(t, len(table), state.pc, i, j)
            bits = (int(read(table, state.x, state.y, p[1])) if isinstance(p, tuple) else p
                    for p in script(f))
            test = (v for bit in bits for v in SLOTS[bit])
            yield from gate(test, targets(t, table, j, last, accept))
    yield from TRANSMIT


def terminal(t, j, flag, *, edit=False, backend="auto"):
    """Raw replay of one enabled SELECT slot, its output map and the two-tick guard."""
    if t < 1 or j not in range(3) or flag not in (2, 3):
        raise ValueError("expected a positive threshold, class 0 to 2 and flag 2 or 3")
    # The literal true rotation is two low commands.
    active = tuple(gate(SLOTS[0]*2, targets(t, SELECT, j, 2, (2,))))
    row = patch([active, TRANSMIT], flag, backend)
    n = len(active)+len(TRANSMIT)
    _, words = sample(row, [(13*n, -6*n, 8), (13*n+2, 2-6*n, 2)],
                      backend, flip=(0, 7) if edit else None)
    return PACKETS.index(int(words[0][::-1], 2)), tuple(map(int, words[1]))


def handoff(c, k, w, b):
    """Tick, absolute site and finite left radius for c turns and w pending cells."""
    if min(c, k, w) < 0 or b not in (0, 1):
        raise ValueError("invalid command length, timer, width or request")
    u, v = divmod(w+2, 3)
    n = (4**u)*(2**v)*(k+1)
    cost = 122+(472320+129280*b)*n
    width = 143+940*(576*n-8)+7569
    return 13*c+2+cost, 2-6*c+cost-width, 19*c+width+w
