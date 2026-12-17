"""A control for the edge observer. Only the first track changes.

Rule 254 expands an interval on the first track. The second track
is stationary. The one-step projection is the same everywhere.
"""
from research.compass.seal.compass_seal import Reading, measure

# Right-moving trace at ray 9, starting at strobe zero.
STRIPE = "1001011010010"


def color(s, site):
    return STRIPE[(site-9+32*s) % 13]


def control(s, steps):
    """Materialize both tracks and measure the projected rows directly."""
    lo, hi = -64*s-2-steps-1, 6+steps+2*143+1
    if s < 0 or steps < 0:
        raise ValueError("negative rank or number of steps")
    active = ((1 << (64*s+9))-1) << (steps+1)
    static = int("".join(color(s, i) for i in range(hi-1, 5, -1)), 2) << (6-lo)
    for _ in range(steps+1):
        inside = active & (active >> 1)
        border = active & ~(active >> 1)
        view = inside | (border & ~static) | (static & ~active)
        yield measure(f"{view:0{hi-lo}b}"[::-1], lo)
        active |= (active << 1) | (active >> 1)


def at(s, tick):
    """Closed form of the control observation for arbitrarily large boards."""
    if s < 0 or tick < 0:
        raise ValueError("negative rank or tick")
    right = tick+6
    return Reading(-64*s-2-tick, right, color(s, right+3) == "1")
