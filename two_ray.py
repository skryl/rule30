"""Externally timed two-counter instructions on the single Rule 30 marker.

Bits are packed in right-moving coordinates. Bit d is ray 14-d. Truncating
at any distance preserves every lower bit through every future tick.
"""
import argparse
from functools import lru_cache
from typing import NamedTuple


def advance(bits, ticks, mask):
    for _ in range(ticks):
        bits = (bits ^ ((bits << 1) | (bits << 2))) & mask
    return bits


def gate(bits):
    """Physical site 19, 14 ticks after the row with marker at 14."""
    return (advance(bits, 14, 1023) >> 9) & 1


@lru_cache(maxsize=32)
def distances(n):
    """Rightmost change after 2^i ticks, for i below n."""
    width = max(32, 3*n)
    while True:
        mask, bits = (1 << width)-1, 1
        sites = []
        for i in range(n):
            bits = advance(bits, 1 << max(0, i-1), mask)
            diff = bits ^ 1
            if not diff:
                break
            sites.append((diff & -diff).bit_length()-1)
        if len(sites) == n:
            return tuple(sites)
        width *= 2


def snapshot(t, n):
    """A prefix of the marker orbit, with no intermediate writes."""
    if t < 0 or n < 1:
        raise ValueError("expected nonnegative time and positive precision")
    sites = distances(n)
    mask = (1 << (sites[-1]+1))-1
    return advance(1, t % (1 << n), mask)


def raw(bits, n):
    return tuple((bits >> d) & 1 for d in distances(n))


def sync(t, wanted):
    """First agreement at or after t. Each cell requires at most one wait."""
    if not wanted:
        return t
    sites = distances(len(wanted))
    mask = (1 << (sites[-1]+1))-1
    bits = snapshot(t, len(wanted))
    for i, (v, d) in enumerate(zip(wanted, sites, strict=True)):
        if ((bits >> d) & 1) != v:
            bits = advance(bits, 1 << i, mask)
            t += 1 << i
    if raw(bits, len(wanted)) != tuple(wanted):
        raise AssertionError("lost an earlier match")
    return t


class State(NamedTuple):
    pc: int
    x: int
    y: int

    def step(self, table):
        pc, x, y = self
        op, *args = table[pc]
        if op == "incX":
            return State(args[0], x+1, y)
        if op == "incY":
            return State(args[0], x, y+1)
        if op == "decX":
            return State(args[x == 0], max(0, x-1), y)
        if op == "decY":
            return State(args[y == 0], x, max(0, y-1))
        return self


def validate(table, state):
    if min(state.x, state.y) < 0 or not 0 <= state.pc < len(table):
        raise ValueError("bad start state")
    for op, *args in table:
        if {"halt": 0, "incX": 1, "incY": 1, "decX": 2, "decY": 2}.get(op) != len(args):
            raise ValueError("bad instruction")
        if any(not 0 <= q < len(table) for q in args):
            raise ValueError("jump outside program")


def packet(table, pc, a, b):
    """Lane sequences include their first missing bead."""
    op = table[pc][0]
    record = [1, a[0], 1, op.endswith("X"), b[0], 0, op == "halt"]
    record.extend(i == pc for i in range(len(table)))
    for j in range(1, max(len(a), len(b))):
        record.extend((a[j] if j < len(a) else 0, b[j] if j < len(b) else 0))
    return tuple(map(int, record))


def code(table, state):
    return packet(table, state.pc, [1]*state.x+[0], [1]*state.y+[0])


def lanes(record, size):
    def lane(active, remaining):
        values = [active]
        for bit in remaining:
            if not values[-1]:
                break
            values.append(bit)
        if values[-1]:
            raise ValueError("missing unary terminator")
        return values
    return (lane(record[1], record[7+size::2]), lane(record[4], record[8+size::2]))


def send(table, record, zero):
    """Use only the raw label, raw lanes and physical selector result."""
    pc = record[7:7+len(table)].index(1)
    op, *args = table[pc]
    a, b = lanes(record, len(table))
    if op == "halt":
        return record
    if op == "incX":
        a.insert(0, 1)
    elif op == "incY":
        b.insert(0, 1)
    elif op == "decX":
        a = a[1:] or [0]
    else:
        b = b[1:] or [0]
    return packet(table, args[zero if op.startswith("dec") else 0], a, b)


def replay(table, start, steps):
    """The source transition is an independent assertion after each request."""
    validate(table, start)
    if steps < 0:
        raise ValueError("negative step count")
    state = start
    wanted = code(table, start)
    t = sync(0, wanted)
    for n in range(steps+1):
        bits = snapshot(t, len(wanted))
        live = raw(bits, len(wanted))
        if live != code(table, state):
            raise AssertionError(("register mismatch", n, live, state))
        zero = gate(bits)
        if zero != int(not (live[1] if live[3] else live[4])):
            raise AssertionError(("selector mismatch", n, bits))
        yield t, state, zero
        if live[6] or n == steps:
            return
        wanted = send(table, live, zero)
        t = sync(t+15, wanted)
        state = state.step(table)


# Transfer X into Y, then remove one unit from Y before stopping.
EXAMPLE = (("decX", 1, 2), ("incY", 0), ("decY", 3, 3), ("halt",))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--steps", type=int, default=12)
    args = parser.parse_args()
    for t, state, zero in replay(EXAMPLE, State(0, args.x, args.y), args.steps):
        print(t, state, "zero", zero)
