"""Single-exponential repeating observation on the ordinary Queue.

This is the arithmetic clock from TrackPairReadShortClock. The path may
jump and the arithmetic uses up to cubic space in the timestamp bit length
for a fixed table. Reader needs only one binary cell on every ordinary tick.
"""

from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_four import pulse


def deadline(program, steps):
    """Exclusive ordinary-tick bound, measured in cyclic tag deletions."""
    if steps < 0:
        raise ValueError("negative step count")
    period = clock(program).period
    return 4608*period*(period+1) << (8*(steps+1))


def appointment(width, epoch, date, first):
    """Replay the winning prefix with the correct strobe residue."""
    return ((9*epoch+(8 if first else 4)-date%3) << (4*(width+1)))+date


def ray(program, strobe):
    """Offset relative to t at t=P*strobe. Independent of the input."""
    if strobe < 0:
        raise ValueError("negative strobe")
    c = clock(program)
    scale = 16*(c.period+1)
    guess = max(0, (strobe//(144*scale)).bit_length()-1)//8
    e = strobe//(144 << (4*guess))
    width = max(0, (e//scale).bit_length()-1)//4
    block = scale << (3*width)
    bits = e//block & ((1 << width)-1)
    mark = (1 << width)+bits
    start = block*mark
    if strobe == (144*start << (4*width)):
        return -2
    drop = ((mark-1 ^ mark)+1).bit_length()-1
    n = max(0, width-drop)
    height = 1 << (3*n)
    i = e-start
    if i < 0 or i >= 8*c.period*height:
        return c.blank
    source, length, output = c.packed(n, bits >> drop)
    if length > n:
        return c.blank
    wait = height-source-1+(output << (3*(n-length)))
    if (strobe == appointment(width, e, wait+7*height, False)
            or strobe == appointment(width, e, wait+3*height, True)):
        return -3-i
    return c.blank


def path(program, tick):
    """One site on each tick, including the fixed edge pulse between data."""
    if tick < 0:
        raise ValueError("negative tick")
    c = clock(program)
    u, j = divmod(tick+3, c.period)
    if j == 3:
        return tick+ray(program, u)
    return tick+c.blank-int(pulse(u%3, False, j))
