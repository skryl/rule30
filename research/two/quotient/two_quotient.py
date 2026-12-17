"""Compile divisibility and scaling orders to ordinary two-counter tables.

The Python API uses literal D and A. The Lean Order stores D-1 and A-1.
Running the compiled table requires only INC, DECJZ and HALT.
"""
from typing import NamedTuple

from research.two_ray.overview.two_ray import EXAMPLE, State, validate


class Order(NamedTuple):
    divisor: int
    multiplier: int
    yes: int
    no: int

    def execute(self, n):
        k, r = divmod(n, self.divisor)
        rate = self.divisor if r else self.multiplier
        cost = n+k+1+r+k*(rate+1)+1
        result = (self.no, n) if r else (self.yes, k*rate)
        return result, cost


def translate(source):
    """Track X and Y by the exponents of 2 and 3 in one number."""
    validate(source, State(0, 0, 0))
    out = []
    for op, *args in source:
        p = 2 if op.endswith("X") else 3
        if op == "halt":
            out.append(None)
        elif op.startswith("inc"):
            out.append(Order(1, p, args[0], args[0]))
        else:
            out.append(Order(p, 1, *args))
    return tuple(out)


def pack(x, y):
    if min(x, y) < 0:
        raise ValueError("negative register")
    return (1 << x)*3**y


def assemble(program):
    """Emit the exact layout of TwoQuotientLabels plus the spare halt."""
    if not program:
        raise ValueError("empty program")
    rows, address = [], {}

    def add(site, op, *targets):
        address[site] = len(rows)
        rows.append((op, *targets))

    def credit(q, ok, amount):
        return ("pay", q, ok, amount-1) if amount else ("take", q, ok)

    for q, order in enumerate(program):
        if order is None:
            add(("read", q, 0), "halt")
            continue
        d, a, yes, no = order
        if min(d, a) < 1 or min(yes, no) < 0 or max(yes, no) >= len(program):
            raise ValueError("invalid arithmetic order")
        add(("save", q), "incY", ("read", q, 0))
        for ok, rate, target in [(False, d, no), (True, a, yes)]:
            add(("take", q, ok), "decY", credit(q, ok, rate), ("read", target, 0))
        for r in range(d):
            nz = ("save", q) if r == d-1 else ("read", q, r+1)
            add(("read", q, r), "decX", nz, credit(q, r == 0, r))
        for ok, rate in [(False, d), (True, a)]:
            for j in range(rate):
                add(("pay", q, ok, j), "incX", credit(q, ok, j))
    table = tuple((op, *(address[t] for t in targets)) for op, *targets in rows)+(("halt",),)
    entries = tuple(address["read", q, 0] for q in range(len(program)))
    validate(table, State(entries[0], 0, 0))
    return table, entries


def replay(program, pc, value, steps):
    """Use the unit table, checking the predicted dates and all intermediate stops."""
    if min(pc, value, steps) < 0 or pc >= len(program):
        raise ValueError("invalid initial state or budget")
    table, entries = assemble(program)
    s = State(entries[pc], value, 0)
    t = 0
    for j in range(steps+1):
        if s != State(entries[pc], value, 0):
            raise AssertionError((t, s, pc, value))
        yield t, pc, value, s
        if program[pc] is None or j == steps:
            return
        (pc, value), count = program[pc].execute(value)
        for _ in range(count):
            if table[s.pc][0] == "halt":
                raise AssertionError(("early halt", t))
            s = s.step(table)
            t += 1


if __name__ == "__main__":
    specimen = translate(EXAMPLE)
    for time, q, n, s in replay(specimen, 0, pack(2, 1), 10):
        print(time, q, n, s)
