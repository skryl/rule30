"""Bit-parallel replay of one moving Rule 30 prefix.

A column records a cell's ENTIRE time series over one period of the
prefix through it.  This costs exponential space in the number of rays,
but supports fast random access and finds rays in order without a table.
"""
from functools import lru_cache


@lru_cache(maxsize=256)
def column(d):
    """Return (period of sites 0..d, packed values of site d at times 0..P-1)."""
    if d < 0:
        return 1, 0
    if d == 0:
        return 1, 1
    n, a = column(d-1)
    m, b = column(d-2)
    if m < n:
        b |= b << m
    # b_d(t+1) = b_d(t) XOR (b_{d-1}(t) OR b_{d-2}(t)).
    # Parallel prefix XOR of the driving bits. The new site starts at 0.
    v, stride = a | b, 1
    while stride < n:
        v ^= v << stride
        stride *= 2
    mask = (1 << n)-1
    out = (v << 1) & mask
    # Odd parity means the second block starts with 1. The entire
    # first block is then complemented and the prefix period doubles.
    if (v >> (n-1)) & 1:
        return n*2, out | ((mask ^ out) << n)
    return n, out


@lru_cache(maxsize=128)
def distance(i):
    """First site whose addition doubles the prefix period to 2^(i+1)."""
    if i < 0:
        raise ValueError("negative index")
    d = distance(i-1)+1 if i else 1
    while column(d)[0] <= 1 << i:
        d += 1
    return d


def bit(t, d):
    period, history = column(d)
    return (history >> (t % period)) & 1


def word(t, n):
    return tuple(bit(t, distance(i)) for i in range(n))


def phase(record, t=0):
    """Earliest marker phase at least t matching this prefix."""
    for i, expected in enumerate(record):
        if bit(t, distance(i)) != expected:
            t += 1 << i
    return t


class Reader:
    """Reject backward measurements while fast-forwarding the actual orbit."""
    def __init__(self):
        self.last = self.reads = 0

    def __call__(self, t, d):
        if t < self.last or d < 0:
            raise ValueError("out-of-order or invalid measurement")
        self.last = t
        self.reads += 1
        return bit(t, d)
