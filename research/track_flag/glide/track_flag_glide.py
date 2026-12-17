"""Clockless local readout on a speed-two, tick-only path.

The detector calls lens once per ordinary tick. Only the position uses a
clock. The fixed table must have the 01111 header condition in the note.
Views are packed from west to east with the first cell at bit zero.
"""

from dataclasses import dataclass

from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_serial import appointment


def centers(c, epoch):
    """At most one reset, one veto and one report in the current epoch."""
    scale = 16*(c.period+1)
    width = max(0, (epoch//scale).bit_length()-1)//4
    block = scale << (3*width)
    bits = epoch//block & ((1 << width)-1)
    mark = (1 << width)+bits
    first = block*mark
    if epoch == first:
        yield c.period*(3 << (2*epoch)), 0
    trim = ((mark-1 ^ mark)+1).bit_length()-1
    n, h = max(0, width-trim), bits >> trim
    height = 1 << (3*n)
    i = epoch-first
    if not 0 <= i < 8*c.period*height:
        return
    source, length, output = c.packed(n, h)
    if length > n:
        return
    wait = height-source-1+(output << (3*(n-length)))
    yield c.period*appointment(epoch, wait+7*height, False), i+1
    yield c.period*appointment(epoch, wait+3*height, True), i+1


def pulse(c, s, d, t):
    depth = c.blank+2+d
    if t < s:
        shift = (3, 2, 0)[s//c.period % 3]
        return max(0, depth-shift-(s-1-t))
    return max(0, depth-(t-s))


def address(program, t):
    """Return an ordinary cell position without inspecting the input."""
    if t < 0:
        raise ValueError("negative tick")
    c = clock(program)
    epoch = max(0, ((t+c.blank+2)//c.period//3).bit_length()-1)//2
    lag = max((pulse(c, s, d, t) for s, d in centers(c, epoch)), default=0)
    return t+c.blank-lag


def lens(old, now):
    """Packed views of offsets -3 through 11 on consecutive ticks."""
    if not (now & 8):
        return None
    predicted = old ^ (old >> 1 | old >> 2)
    patch = now >> 3 & 511
    compatible = [v for v in (-2, -1, 0, 1, 2)
                  if predicted >> (v+2) & 511 == patch]
    for v in (-2, -1, 1):
        if all(j == v for j in compatible):
            return v
    return None


@dataclass
class Reader:
    old: int | None = None
    armed: bool = False

    def read(self, now):
        """Supply every view in order starting at t=0."""
        signal = lens(now if self.old is None else self.old, now)
        self.old = now
        return self.accept(signal)

    def accept(self, signal):
        """Process a decoded symbol. Silence leaves the state unchanged."""
        hit = self.armed and signal == 1
        if signal is not None:
            self.armed = signal == -2
        return hit
