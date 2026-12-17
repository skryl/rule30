"""The four-state reader. Every ordinary tick supplies exactly one cell."""

from dataclasses import dataclass
from research.track_pair_read.overview.track_pair_read_clock import clock


def pulse(phase, bit, index):
    """Nine-bit frame with the raw observation in position 3."""
    if index == 3:
        return bool(bit)
    return index in ((2, 6), (0, 4), (1, 4))[phase]


def path(program, tick):
    """Absolute address, independent of the input and the reader state."""
    if tick < 0:
        raise ValueError("negative tick")
    c = clock(program)
    u, j = divmod(tick+3, c.period)
    if j == 3:
        return tick+c.ray(u)
    return tick+c.blank-int(pulse(u % 3, False, j))


@dataclass
class Reader:
    # The two leading zeroes and one high of the first frame
    # precede ordinary tick 0, so the initial state is 1.
    state: int = 1

    def read(self, bit):
        """One bit in, one Boolean report out. No clock parameter."""
        hit = self.state == 3 and bool(bit)
        self.state = ((0, 1), (1, 2), (3, 0), (0, 1))[self.state][int(bit)]
        return hit
