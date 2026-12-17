"""Negative control for a time-only, one-cell halt criterion.

The bit stream is the same on Rule 30 and the right shift (Rule 240).
The translated initial patch retains every cell of the ordinary queue.
This path is an external verifier, even with a constant operation count
on clock-sized words and no state at all in the one-bit recognizer.
"""

from research.compass_queue.overview.compass_queue import body, encode
from research.general.rule30.rule30 import Row
from research.track_pair_read.overview.track_pair_read_clock import clock


def dist(period, a):
    return 8*(period+1)*a*a


def install(program, w):
    row = encode(program, w)
    return Row(row.data, row.start-dist(clock(program).period, body(w)))


def rank(u):
    return (u & -u).bit_length()-1 if u else 0


def proposal(program, e):
    c = clock(program)
    scale = 16*(c.period+1)
    if e < scale:
        return None
    n = ((e//scale).bit_length()-1)//7
    x = (e//(scale << (6*n))) & ((1 << n)-1)
    source, length, output = c.packed(n, x)
    if length > n:
        return None
    a = source-(output << (3*(n-length)))
    return a if a >= 0 else None


def path(program, t):
    """Absolute site. The recognizer reports the raw bit at this site."""
    if t < 0:
        raise ValueError("negative tick")
    c = clock(program)
    u, j = divmod(t, c.period)
    a = proposal(program, rank(u)) if j == 0 else None
    return t+c.blank if a is None else t+c.blank-1-dist(c.period, a)


def shift(row, t, x):
    """The whole of Rule 240 on a finite row between two zero tails."""
    i = x-t-row.start
    return 0 <= i < len(row.data) and row.data[i] == "1"


def width(program, epoch):
    """Depth of the scheduled excursion from the blank ray."""
    if epoch < 0:
        raise ValueError("negative epoch")
    a = proposal(program, rank(epoch))
    return 0 if a is None else 1+dist(clock(program).period, a)


def lag(program, epoch, delta):
    """Signed delta from the epoch midpoint, which may be too large to store."""
    return max(0, width(program, epoch)-max(0, -delta, delta-1))


def walk(program, t):
    """Bounded speed version. An absolute site, with increments 0, 1 or 2."""
    if t < 0:
        raise ValueError("negative tick")
    c = clock(program)
    e = max(0, (t//(2*c.period)).bit_length()-1)
    return t+c.blank-lag(program, e, t-((3*c.period) << e))


def alarm(now, later):
    """Three consecutive sites now, two consecutive sites one tick later."""
    return (tuple(now) == (1, 0, 0) and tuple(later) == (1, 0))
