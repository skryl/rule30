"""Two external moving probes reading arithmetic from a fixed divider.

The raw Rule 30 field is read-only. An instruction begins at a physical
port. One probe follows a fixed cadence. The other changes course on two
bits. Their first phase-matched contact locates the next port. Absolute
dates and sites below are simulator coordinates, never cells written to
the field. The probes can move arbitrarily far apart.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_bundle_chain_flow as flow
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_digits import Port
from research.general.orbits.orbits import sample


def step(p, dt, dx):
    if abs(dx) > dt:
        raise ValueError("step outside light cone")
    return Port(p.tick+dt, p.site+dx)


def stamp(d, stages, pulses=0):
    delay = 15*pulses
    return (14850+1140*d)*stages+delay, -(6946+547*d)*stages+delay


def collision(p, d, a, q):
    """Merge the two calendars in time order until both probes coincide."""
    left = step(p, *stamp(d, d+1, 1))
    right = q
    dl, dr = stamp(d, a+1, 1), stamp(d, 1)
    while left != right:
        if left.tick <= right.tick:
            left = step(left, *dl)
        else:
            right = step(right, *dr)
    return left


class Trip(NamedTuple):
    start: Port
    trigger: Port
    alarm: bool
    lag: int
    residue: int
    contact: Port
    end: Port


def trip(cell, p, d, a, b=None):
    """Use b=None for the identity pass. Require an admitted row at p."""
    if d < 1 or a < 0 or (b is None and a != d) or (b is not None and b < 0):
        raise ValueError("invalid affine pass")
    r = p
    while cell(r):
        r = step(r, *stamp(d, 1, 1))
    q = step(r, 780, -340)
    z = 0
    while not cell(q):
        z += 1
        if z == d:
            raise ValueError("missing first high")
        q = step(q, *stamp(d, 1))
    digit = (-z) % d
    if b is None:
        b = digit
    dt, dx = stamp(d, d+1-z, 1)
    contact = collision(p, d, a, step(q, dt-780, dx+340))
    end = step(contact, *stamp(d, (a+1)*z+(d+1)*b, a if z else 0))
    return Trip(p, r, z == 0, z, digit, contact, end)


def instruction(cell, p, table):
    d = len(table)
    fetch = trip(cell, p, d, d)
    a, b = table[fetch.residue]
    run = trip(cell, fetch.end, d, a, b)
    if fetch.residue != run.residue:
        raise ValueError("first pass failed to preserve the digit")
    return fetch, run


def live(row, table, count, *, backend="auto"):
    """Sample the original seed directly, with no input supplied to the reader."""
    def cell(p):
        return sample(row, [(p.tick, p.site, 1)], backend)[1][0] == "1"

    p = Port()
    for _ in range(count):
        fetch, run = instruction(cell, p, table)
        yield fetch, run
        p = run.end


def encode(length, pc, x, y):
    if min(length, pc, x, y) < 0:
        raise ValueError("negative program length, label or register")
    w = (length+1)*2**x*3**y
    return 6*w if pc >= length else w+pc+1


def compile_cm(program):
    """CM2 opcodes incX, incY, ('decX', dest), ('decY', dest).

    A missing instruction halts. Unused slots are identity operations.
    """
    m = len(program)
    labels = m+1
    d = 6*labels
    table = [(d, r) for r in range(d)]
    for pc, op in enumerate(program):
        for digit in range(6):
            target = pc+1
            if op == "incX":
                a, b = 12, 2*digit
            elif op == "incY":
                a, b = 18, 3*digit
            else:
                name, dest = op
                if name not in ("decX", "decY") or dest < 0:
                    raise ValueError("bad decrement")
                divisor = 2 if name == "decX" else 3
                if digit % divisor:
                    a, b = 6, digit
                else:
                    a, b = 6//divisor, digit//divisor
                    target = min(m, dest)
            r = labels*digit+pc+1
            if target == m:
                table[r] = (d*a, d*b)
            else:
                table[r] = (labels*a, labels*b+target+1)
    return tuple(table)


def evaluate(table, value):
    q, r = divmod(value, len(table))
    a, b = table[r]
    return a*q+b


def witness(table, i, count):
    """Plan the windows for a fast diagnostic replay, using expected arithmetic.

    Neither this calculation nor its guessed trigger indices are used in live().
    """
    if not table or min(i, count) < 0:
        raise ValueError("bad table, input or count")
    d = len(table)
    p = Port()
    requests = {}

    def put(site, bit):
        if requests.setdefault(site, bit) != bit:
            raise ValueError("conflicting predictions")

    def unary(p, j):
        for k in range(j+1):
            put(step(p, 15*k, 15*k), k < j)

    unary(p, i)
    for _ in range(count):
        u = i % d
        r = i+(i+d-1)//d
        z = (-i) % d
        for a, b in ((d, u), table[u]):
            for n in range(r+1):
                put(Port(*p.relative(*flow.gate(d, n))[:2]), n < r)
            for l in range(z+1):
                put(Port(*p.relative(*flow.lag_bit(d, r, l))[:2]), l == z)
            s = (a+1)*(r+z)+(d+1)*(b+1)
            k = r+1+(a if z else 0)
            p = step(p, *stamp(d, s, k))
            i = a*(i//d)+b
            unary(p, i)
    return requests, p


def replay(table, i, count, *, backend="auto"):
    """Check every gate, lag and unary diagnostic on a single native cone."""
    requests, end = witness(table, i, count)
    points = sorted(requests)
    engine, bits = sample(flow.machine(len(table), i),
                          [(p.tick, p.site, 1) for p in points], backend)
    cells = dict(zip(points, (b == "1" for b in bits)))
    if requests != cells:
        raise ValueError("raw cell mismatch")
    trace = []
    p = Port()
    for _ in range(count):
        f, v = instruction(cells.__getitem__, p, table)
        p = v.end
        trace.append((f, v))
    if p != end:
        raise ValueError("contact timing disagrees with independently planned windows")
    return engine, trace


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=int)
    parser.add_argument("count", type=int)
    args = parser.parse_args()
    # A short two-row table. Even values halve, odd values halve and add two.
    table = ((1, 0), (1, 2))
    engine, trace = replay(table, args.input, args.count)
    print(engine)
    for f, v in trace:
        print("fetch", f)
        print("execute", v)


if __name__ == "__main__":
    main()
