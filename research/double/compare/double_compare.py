"""Signed launch states for the two-counter comparisons in DoubleCompare.lean."""
from research.double.counter.double_counter import State
from research.double.port.double_port import BASE

# (A, C) at B's one zero, indexed by the distance to C's zero modulo 32.
# Rule30/DoubleScheduleTimed.lean checks both neighbors of each pulse.
_TEMPLATE = (
    (2, 0), (2, 1), (2, 2), (1, 1), (4, 3), (3, 1), (2, 4), (1, 3),
    (1, 4), (3, 3), (3, 4), (2, 6), (5, 6), (4, 7), (2, 8), (1, 7),
    (1, 8), (1, 9), (3, 8), (3, 9), (2, 10), (1, 11), (4, 11), (3, 11),
    (2, 12), (2, 13), (1, 13), (4, 14), (3, 13), (1, 15), (5, 15), (3, 15),
)


def timed(i, j):
    """Isolated B and C zeros at signed command dates i and j."""
    periods, k = divmod(j-i, 32)
    a, c = _TEMPLATE[k]
    return State(a, 0, c+16*periods).at(-i)


def pulse(i, j, mask=BASE):
    """A joint zero exactly at command 32*i iff i == j, for every mask."""
    return State(2, 30*i, 16*j, mask)


def scaled(i, j, mask=BASE):
    """Place the first B and C zeros at 32*i and 32*j using one fixed phase."""
    for p in range(1, 16):
        if not (mask >> p) & 1:
            return State(p-1, 30*i, 16*j, mask)
    raise ValueError("first-report order requires a clear bit in phases 1 through 15")
