"""Finite diagonal-period test for a returning Rule 30 controller."""


def frame(bits, ticks):
    """Low bit is west. A right-truncated result depends only on supplied bits."""
    for _ in range(ticks):
        bits ^= bits >> 1 | bits >> 2
    return bits


def mismatch(bits, d, period, interval):
    """Find the easternmost changed ray or return None.

    Supply sites -2*period-interval through d+2*period, west first.
    A None result certifies a global diagonal period only under both
    the infinite half-line hypotheses of TrackBoundary.exact.
    """
    if period < 1 or interval < 1 or d < 0:
        raise ValueError("positive period and interval, nonnegative header address required")
    width = d + 2*period + interval + 1
    if bits < 0 or bits.bit_length() > width + 2*period:
        raise ValueError("invalid light cone")
    difference = (frame(bits, period) ^ bits) & ((1 << width) - 1)
    return d + difference.bit_length() - width if difference else None
