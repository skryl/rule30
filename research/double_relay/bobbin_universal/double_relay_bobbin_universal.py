"""Replay the fixed interpreter in DoubleRelayBobbinUniversalDefs.

Only the six prime exponents of the packed counter are materialized in
replay(). The first input supplies the entire source program. Every jump
after initialization uses the same fixed 42 arithmetic orders. literal()
also checks a tiny input against the compiled INC/DECJZ/HALT table.
"""
import argparse
from math import prod
from typing import NamedTuple

from research.two.quotient.two_quotient import Order, assemble
from research.two_ray.overview.two_ray import EXAMPLE, State, validate


PRIMES = (7, 11, 13, 2, 3, 5)
OPS = ("halt", "incX", "incY", "decX", "decY")
READERS = ("skip", "op0", "op1", "op2", "op3", "op4", "discard", "target")
STAGES = ("copy", "restore", "seek", "upX", "upY", "downX", "downY",
          "write", "clear", "stop") + tuple(
    f"{action}.{reader}" for reader in READERS
    for action in ("pair", "low", "back0", "back1"))
COPY, STOP = STAGES.index("copy"), STAGES.index("stop")


def _interpreter():
    # Literal divisors and multipliers. Lean stores both minus one.
    def order(d, a, yes, no):
        return Order(d, a, STAGES.index(yes), STAGES.index(no))

    yield order(7, 15, "copy", "restore")
    yield order(5, 7, "restore", "seek")
    yield order(2, 1, "pair.skip", "pair.op0")
    yield order(1, 11, "pair.target", "stop")
    yield order(1, 13, "pair.target", "stop")
    yield order(11, 1, "pair.target", "pair.discard")
    yield order(13, 1, "pair.target", "pair.discard")
    yield order(1, 8, "pair.target", "stop")
    yield order(3, 1, "clear", "copy")
    yield None
    # Dispatch when the bit read from S is zero or one.
    dispatch = (("pair.skip", "seek"), ("pair.op1", "stop"),
                ("pair.op2", "upX"), ("pair.op3", "upY"),
                ("pair.op4", "downX"), ("stop", "downY"),
                ("pair.discard", "pair.target"), ("write", "clear"))
    for r, exits in zip(READERS, dispatch, strict=True):
        yield order(9, 5, f"pair.{r}", f"low.{r}")
        yield order(3, 1, f"back1.{r}", f"back0.{r}")
        for bit, target in enumerate(exits):
            yield order(5, 3, f"back{bit}.{r}", target)


INTERPRETER = tuple(_interpreter())
PROGRAM, ENTRIES = assemble(INTERPRETER)
ENTRY = ENTRIES[COPY]


def field(n, rest):
    return ((rest << 1) + 1) << n


def data(table):
    """Three little-endian unary fields per instruction in source order."""
    validate(table, State(0, 0, 0))
    result = 0
    for op, *args in reversed(table):
        yes, no = (args + [0, 0])[:2]
        result = field(OPS.index(op), field(yes, field(no, result)))
    return result


class Registers(NamedTuple):
    p: int
    x: int
    y: int
    i: int
    s: int
    t: int

    def pack(self):
        """Build the literal integer for tiny programs only."""
        return prod(a**b for a, b in zip(PRIMES, self, strict=True))


def initial(table, state):
    validate(table, state)
    return Registers(data(table), state.x, state.y, 3*state.pc, 0, 0)


def _factors(n):
    powers = []
    for p in PRIMES:
        k = 0
        while n % p == 0:
            k += 1
            n //= p
        powers.append(k)
    if n != 1:
        raise ValueError("unexpected prime in fixed interpreter")
    return Registers(*powers)


_FACTORS = {a: _factors(a) for row in INTERPRETER if row for a in row[:2]}


class Visit(NamedTuple):
    orders: int
    stage: int
    reg: Registers

    def read(self):
        """A source configuration is available at the copy boundary."""
        if self.stage != COPY or self.reg.s or self.reg.t or self.reg.i % 3:
            raise ValueError("not a copy boundary")
        return State(self.reg.i // 3, self.reg.x, self.reg.y)

    def jump(self, batch=True):
        """Execute one order or an entire self-loop through its failing exit."""
        row = INTERPRETER[self.stage]
        if row is None:
            return self
        d, a, yes, no = row
        need, gain = _FACTORS[d], _FACTORS[a]
        available = min((v//u for u, v in zip(need, self.reg) if u), default=1)
        if not available:
            return Visit(self.orders+1, no, self.reg)
        loop = batch and yes == self.stage
        if loop and (d == 1 or any(u*v for u, v in zip(need, gain))):
            raise AssertionError("self-loop must consume disjoint primes")
        count = available if loop else 1
        reg = Registers(*(v + count*(w-u) for v, u, w in zip(self.reg, need, gain)))
        return Visit(self.orders + count + int(loop), no if loop else yes, reg)


def replay(table, state, steps):
    """Yield the start and up to steps interpreter returns, stopping at HALT."""
    if steps < 0:
        raise ValueError("negative budget")
    visit = Visit(0, COPY, initial(table, state))
    yield visit
    for _ in range(steps):
        visit = visit.jump()
        while visit.stage not in (COPY, STOP):
            visit = visit.jump()
        yield visit
        if visit.stage == STOP:
            return


def _repeat(loop, dx, dy):
    """Number of extra traversals with identical DECJZ branches.

    On traversal j each visited register is its recorded value plus j
    times its loop displacement. Every positive DEC must remain positive.
    A zero DEC requires zero displacement to allow another traversal.
    """
    limits = []
    for s in loop:
        op = PROGRAM[s.pc][0]
        if op not in ("decX", "decY"):
            continue
        v, delta = (s.x, dx) if op == "decX" else (s.y, dy)
        if v == 0 and delta != 0:
            return 0
        if v > 0 and delta < 0:
            limits.append((v-1)//-delta)
    if not limits:
        raise AssertionError("unbounded unit loop")
    return min(limits)


def unit_block(stage, n, fast=True):
    """Run the assembled unit table to the next order entry with Y empty.

    The optional acceleration uses only instruction addresses, visited
    register values and the DECJZ guards on one observed loop traversal.
    """
    if n < 0 or not 0 <= stage < len(STAGES):
        raise ValueError("invalid stage or value")
    s = State(ENTRIES[stage], n, 0)
    elapsed = 0
    seen, path = {}, []
    while PROGRAM[s.pc][0] != "halt":
        if fast and s.pc in seen:
            loop = path[seen[s.pc]:]
            dx, dy = s.x-loop[0].x, s.y-loop[0].y
            extra = _repeat(loop, dx, dy)
            s = State(s.pc, s.x+extra*dx, s.y+extra*dy)
            elapsed += extra*len(loop)
            path.clear()
            seen.clear()
        if fast:
            seen[s.pc] = len(path)
            path.append(s)
        s = s.step(PROGRAM)
        elapsed += 1
        if s.y == 0 and s.pc in ENTRIES:
            break
    return elapsed, s


def literal():
    """Compare exponent, integer and compiled CM2 executions for [HALT]."""
    visit = Visit(0, COPY, initial((("halt",),), State(0, 0, 0)))
    n = visit.reg.pack()
    elapsed = 0
    yield visit, elapsed, State(ENTRY, n, 0)
    while visit.stage != STOP:
        ticks, s = unit_block(visit.stage, n)
        (q, n), predicted = INTERPRETER[visit.stage].execute(n)
        visit = visit.jump(batch=False)
        if (ticks != predicted or s != State(ENTRIES[q], n, 0)
                or q != visit.stage or n != visit.reg.pack()):
            raise AssertionError((visit, ticks, s, predicted, q, n))
        elapsed += ticks
        yield visit, elapsed, s


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--literal", action="store_true")
    parser.add_argument("--steps", default=12, type=int)
    args = parser.parse_args()
    print("stages", len(STAGES), "instructions", len(PROGRAM), "entry", ENTRY)
    if args.literal:
        for v, t, state in literal():
            print(v.orders, STAGES[v.stage], t, state)
    else:
        for v in replay(EXAMPLE, State(0, 2, 1), args.steps):
            print(v.orders, STAGES[v.stage], v.reg)
