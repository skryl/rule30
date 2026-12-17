"""A chronological, single-orbit reader for arbitrary two-counter tables.

Spatial arguments to the reader are distances d below the moving
right edge. A probe (t,d) reads physical cell t+14-d. Only the fixed
header uses an address table. All other addresses are found in flight.
"""
from collections import deque
from functools import lru_cache
import argparse

from research.two_ray.overview.two_ray import EXAMPLE, State, advance, code, distances, raw, snapshot, sync, validate


@lru_cache(maxsize=256)
def period(d):
    """Compute the exact period of a finite projection for the replay backend."""
    mask = (2 << d)-1
    bits, step = advance(1, 1, mask), 1
    while bits != 1:
        bits = advance(bits, step, mask)
        step *= 2
    return step


class Marker:
    """Fast-forward a rightmost projection. Reject reads of any earlier row."""

    def __init__(self):
        self.last = self.reads = 0

    def __call__(self, t, d):
        if t < self.last or d < 0:
            raise ValueError("out-of-order or invalid measurement")
        self.last = t
        self.reads += 1
        bits = advance(1, t % period(d), (2 << d)-1)
        return (bits >> d) & 1


def initial(table, head, zero):
    """Compute the fixed-size control state, including the next leading beads."""
    pc = head[7:7+len(table)].index(1)
    op, *args = table[pc]
    nxt = args[zero if op.startswith("dec") else 0]
    new = [head[1], head[4]]
    operand = int(op.endswith("Y"))
    if op.startswith("inc"):
        new[operand] = 1
    else:
        new[operand] &= head[7+len(table)+operand]
    next_op = table[nxt][0]
    fixed = [1, new[0], 1, next_op.endswith("X"), new[1], 0, next_op == "halt"]
    fixed.extend(nxt == k for k in range(len(table)))
    return op, fixed, new


def sweep(table, head, zero, t, read, *, rom=()):
    """Return the next date using only chronological read(t,d) calls.

    The last five distances suffice for the current probe and both
    neighbouring data slots. No register length or previous row is supplied.
    """
    op, fixed, active = initial(table, head, zero)
    fixed[7:7] = rom  # Optional immutable instruction fields precede the PC.
    recent = deque([1, 3], maxlen=5)
    i, delta, base, half = 0, 1, t+64, 1
    while True:
        # First changed site at a delay of 2^(i+2). No data lookahead.
        d = recent[-1]
        while True:
            d += 1
            previous = read(base, d)
            changed = previous != read(base+4*half, d)
            base += 16*half
            if changed:
                break
        recent.append(d)
        if i < len(fixed):
            bit = fixed[i]
        else:
            side = (i-len(fixed)) % 2
            if not side and not any(active):
                return base+delta
            shift = 0
            if side == int(op.endswith("Y")):
                shift = -2 if op.startswith("inc") else 2
            if shift == -2 and i < len(fixed)+2:
                # The very first data slots follow the split header.
                v = head[4 if side else 1]
            else:
                v = read(base, recent[-3+shift])
            active[side] &= v
            bit = active[side]
        if bit != read(base+delta, recent[-3]):
            delta += half
        base += base-t
        half *= 2
        i += 1


def observe(table, t, read):
    """Follow raw labels until halted. The caller decides how many to request."""
    headers = distances(9+len(table))
    while True:
        header = [read(t, d) for d in headers]
        pc = header[7:7+len(table)].index(1)
        if header[6]:
            yield t, pc, None
            return
        zero = read(t+14, 9)
        yield t, pc, zero
        t = sweep(table, header, zero, t, read)


def replay(table, state, steps, read=None):
    validate(table, state)
    if steps < 0:
        raise ValueError("negative steps")
    if read is None:
        read = Marker()
    t0 = sync(0, code(table, state))
    for i, (t, pc, zero) in enumerate(observe(table, t0, read)):
        # Independent check, outside the chronological observer.
        expected = code(table, state)
        if pc != state.pc or raw(snapshot(t, len(expected)), len(expected)) != expected:
            raise AssertionError(("record", i, t, pc, state))
        if (zero is None) != bool(expected[6]):
            raise AssertionError(("halt", i, pc))
        if zero is not None and zero != int(not (expected[1] if expected[3] else expected[4])):
            raise AssertionError(("branch", i, pc))
        yield t, state, zero
        if i == steps or zero is None:
            return
        state = state.step(table)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--steps", type=int, default=10)
    args = parser.parse_args()
    reader = Marker()
    for time, s, result in replay(EXAMPLE, State(0, args.x, args.y), args.steps, reader):
        print(time, s, result, reader.reads)
