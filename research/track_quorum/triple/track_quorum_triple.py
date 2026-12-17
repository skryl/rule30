"""Three-state receiver on a time-only arithmetic path.

This wraps the arithmetic Wide schedule from TrackPairReadClock. Every
nonblank reading is one of three phase replicas of an actual strobe bit.
The machine itself sees only the current bit.
"""

from dataclasses import dataclass

from research.track_pair_read.overview.track_pair_read_clock import clock


@dataclass
class Receiver:
    state: int = 0

    def read(self, bit):
        report = bool(bit and self.state == 0)
        self.state = 0 if bit else (self.state+1) % 3
        return report


def scale(period):
    if period <= 0 or period & (period-1):
        raise ValueError("expected a positive power of two")
    return period * (4 if period % 3 == 1 else 8)


def stage(t):
    if t < 0:
        raise ValueError("negative strobe")
    return ((t+1).bit_length()-1)//2


def index(period, u):
    """The decoded label is provisional. In gaps it has no active date."""
    if u < 0:
        raise ValueError("negative date")
    unit = 9*scale(period)
    k = max(0, (u//unit).bit_length()-1)//4
    return max(0, u//(unit << (2*k))-1)


def dates(period, t):
    size = scale(period) << (2*stage(t))
    base = 9*(t+1)*size
    source = period*t
    residues = ((2, 1, 0), (2, 2, 2), (1, 0, 2))[t % 3]
    return tuple(base + (3*i+(r-source) % 3)*size + source
                 for i, r in enumerate(residues))


def position(program, u):
    q = clock(program)
    t = index(q.period, u)
    offset = q.ray(t) if u in dates(q.period, t) else q.blank
    return u+offset
