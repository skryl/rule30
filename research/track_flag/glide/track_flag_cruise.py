"""Monotone clockless readout. Only address() needs the time."""

from dataclasses import dataclass

from research.track_flag.glide.track_flag_glide import Reader as Register, centers
from research.track_pair_read.overview.track_pair_read_clock import clock


def pulse(c, s, d, t):
    depth = c.blank+2+d
    if t >= s:
        return max(0, depth-(t-s))
    if s == t+1:
        return depth
    kind = s//c.period % 3
    if s == t+2:
        return depth+1 if kind == 1 else depth-1
    return max(0, depth-(s-(1 if kind == 0 else 3)-t))


def address(program, t):
    if t < 0:
        raise ValueError("negative tick")
    c = clock(program)
    epoch = max(0, ((t+c.blank+2)//c.period//3).bit_length()-1)//2
    lag = max((pulse(c, s, d, t) for s, d in centers(c, epoch)), default=0)
    return t+c.blank-lag


def lens(old, now):
    """Prior and current packed views cover offsets -3 through 15."""
    predicted = old ^ (old >> 1 | old >> 2)
    patch = now >> 1 & 32767
    alternatives = [v for v in range(3) if predicted >> v & 32767 == patch]
    return alternatives[0] if len(alternatives) == 1 else None


def decode(high, a, b, c):
    if not high or a is None or b is None or c != 1:
        return None
    return 1 if a == 2 else -1 if b == 2 else -2


@dataclass
class Reader:
    old: int | None = None
    a: int | None = None
    b: int | None = None
    armed: bool = False

    def read(self, now):
        """Supply every packed view from tick zero, west at the low bit."""
        c = lens(now if self.old is None else self.old, now)
        if self.old is None:
            self.a = self.b = c
        signal = decode(now & 8, self.a, self.b, c)
        self.old, self.a, self.b = now, self.b, c
        return Register.accept(self, signal)
