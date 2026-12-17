"""A common fixed alarm for the moving two-place Rule 30 queue."""

from research.compass_queue.flare.compass_queue_flare import bit
from research.march.vault.march_vault import western
from research.march.vault_alarm.march_vault_alarm import RELEASE
from research.moving_reel.march_fifo.moving_reel_march_fifo import FIRST, KEEP, instructions
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row

ADAPT = ((0x3543e74, 0x1196, 0x838102), (0x3543eb4, 0x11b6, 0x838002))


def install(program, x, y, invert=False):
    """Only the two literal pins depend on x and y."""
    if x not in (0, 1) or y not in (0, 1) or invert not in (0, 1):
        raise ValueError("binary pins and polarity required")
    commands = [KEEP, KEEP] + instructions(program) + [FIRST, ADAPT[invert], RELEASE]
    length = len(commands)
    start = 156*length+17
    pins = f"{0x94577+4096*x+2048*y:024b}"[::-1]
    return Row(western(commands, 845*length)+pins, start,
               "".join(bit(234+start-j) for j in range(143)), "0")


def location(n, turn, second):
    """Time and absolute coordinate of the selected emitted operand."""
    if not 0 <= turn < n or second not in (0, 1):
        raise ValueError("invalid emission")
    i = 2+5*turn+1+second
    return 26*i, 1001*(5*n+5)+17-13*i+12


def patched(row, tick, site):
    """Compute a second *initial* row with a single-cell difference at tick.

    In reverse time, keep the right exterior and solve the left input of
    each neighborhood until both predecessor rows synchronize. This is
    used for the latch comparison only.
    """
    lo = row.start-tick-1
    stop = row.start+len(row.data)+tick+1
    mask = (1 << (stop-lo))-1
    x = int(cone(row, lo, stop)[::-1], 2)
    history = []
    for _ in range(tick):
        history.append(x)
        x = ((x << 1) ^ (x | (x >> 1))) & mask
    difference = 1 << (site-lo)
    for u in reversed(history):
        j = difference.bit_length()-1
        last = (difference & -difference).bit_length()-1
        # d encodes the changes at j and j+1 of the predecessor.
        d = 0
        prior = 0
        while j >= last or d:
            if j <= tick:
                raise AssertionError("predecessor escaped the verified patch")
            old = (u >> j) & 3
            new_bit = ((difference >> j) & 1) ^ bool(old) ^ bool(old ^ d)
            d = 2*(d & 1)+new_bit
            prior |= new_bit << (j-1)
            j -= 1
        difference = prior
    if difference >> (tick+1+len(row.data)):
        raise AssertionError("unexpected change beyond input")
    data = int(row.data[::-1], 2) ^ (difference >> (tick+1))
    return Row(f"{data:0{len(row.data)}b}"[::-1], row.start, row.left, row.right)


def replay(row, n, backend="auto", *, flip=None):
    """Run one light cone. An optional edit is a separate diagnostic."""
    length = 5*n+5
    offset = 1001*length+17
    taps = [(26*j, offset-13*j, 24) for j in range(length+1)]
    end = 2002*length+47+143
    schedule = sorted(taps + [(t, 0, 1) for t in range(end+1)])
    name, seen = sample(row, schedule, backend, flip=flip)
    lane = tuple(int(v[::-1], 2) for v in seen if len(v) == 24)
    column = "".join(v for v in seen if len(v) == 1)
    at = column.find("010")
    return name, lane, column, None if at < 0 else at+2
