"""Clock-sized arithmetic for a delay polynomial in the log of original time.

Run the short schedule after a strictly increasing dilation. At every active
tick the packed arrays fit even if the only word size is the clock length.
Python itself charges nonconstant time per arithmetic operation.
"""

from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_four import pulse
from research.track_pair_read.overview.track_pair_read_short import deadline as short_deadline, ray as short_ray


def budget(c, n):
    pitch = (4*(n+1)*(c.longest+1)+4)*n
    return 4*pitch*(n+1)*(len(c.rules)+1)


def bits(program, u):
    if u < 0:
        raise ValueError("negative strobe")
    c = clock(program)
    scale = 16*(c.period+1)
    x = max(0, (u//(144*scale)).bit_length()-1)
    return max(0, u.bit_length()-1)+4+budget(c, x//4-x//8)


def time(program, u):
    """Date of the new physical strobe for original strobe u."""
    return (3 << bits(program, u))+u


def decode(program, strobe):
    """Reject empty slots before a potentially large packed calculation."""
    if strobe < 0:
        raise ValueError("negative strobe")
    k = max(0, strobe.bit_length()-2)
    u = strobe-(3 << k)
    return u if u >= 0 and bits(program, u) == k else None


def ray(program, strobe):
    u = decode(program, strobe)
    return clock(program).blank if u is None else short_ray(program, u)


def path(program, tick):
    if tick < 0:
        raise ValueError("negative tick")
    c = clock(program)
    t, j = divmod(tick+3, c.period)
    if j == 3:
        return tick+ray(program, t)
    return tick+c.blank-int(pulse(t%3, False, j))


def deadline(program, steps):
    """Exclusive bound in ordinary ticks for a cyclic-tag step limit."""
    c = clock(program)
    return c.period*time(program, short_deadline(program, steps)//c.period)
