"""Literal Duo read windows with independently selected Flare phases.

The CTS clock supplies exact times. The far larger Rule 30 evolution is
not run here. Supply the physical tap distance for an absolute site, or
a residue representative to compute only its phase.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_relay_bobbin_track.latch_duo.double_relay_bobbin_track_latch_duo import clock, detect

PITCH = 143


@dataclass(frozen=True)
class Command:
    index: int
    tick: int
    unit: int
    head: str
    copies: int
    capacity: int

    def date(self, k):
        if k < 0:
            raise ValueError("negative retry")
        return self.tick + 28*self.unit*k

    def bounds(self, k):
        """Return inclusive site bounds, independent of tap calibration."""
        t = self.date(k)
        return t-4*self.unit+1, t-(3*self.index+6)

    def site(self, k, distance):
        if not 3*self.index+5 < distance < 4*self.unit:
            raise ValueError("distance outside tap bounds")
        return self.date(k)-distance

    def start(self, j):
        if not 0 <= j < self.copies:
            raise ValueError("copy outside allocation")
        return PITCH*(self.capacity+j)

    def select(self, j, phase, distance, *, flare=True):
        """Distance modulo 143 suffices for this selection."""
        start = self.start(j)
        speed, origin = (40, 38) if flare else (1, 0)
        shift = phase + distance - origin - speed*self.date(start)
        return start+(shift*pow(speed*28*self.unit, -1, PITCH)) % PITCH


@dataclass(frozen=True)
class Preview:
    """Orientation at a fourth retry, using a measured pair at 10U+1.

    The pair gives the cells one and two positions west of that tap.
    Supplying it separately lets callers test all four calibrations.
    """
    command: Command
    near: bool
    far: bool

    @property
    def time(self):
        return 10*self.command.unit+1

    @property
    def shift(self):
        return 7 if self.command.index >= 16 and not self.near else 0

    @property
    def vertical(self):
        return self.near == self.far

    def instant(self, k):
        return self.command.date(4*k)+self.shift

    def select(self, j, phase, distance):
        c = self.command
        base = 38+40*c.tick-distance
        target = (phase+3*base-40*self.shift)*36
        return c.select(j, target, distance)

    def readout(self, j, phase, distance):
        """Choose the phase of the initial zero in the straight word."""
        heading = 1 if self.vertical else -2
        return self.select(j, phase-heading, distance)


def windows(payload, word, commands, copies=lambda i: 1):
    capacity = 0
    for i, p in enumerate(clock(payload, word, commands, literal=True)):
        n = copies(i)
        if n < 0:
            raise ValueError("negative count")
        capacity += n
        yield Command(i, p.read, (p.read-p.launch)//3, p.head, n, capacity)


def example(payload, word, commands, phase, distance_mod):
    """Return command numbers of successful pairs, using every copy."""
    kept = []
    for c in windows(payload, word, commands, lambda i: 1+i%4):
        if c.head == "1":
            for j in range(c.copies):
                k = c.select(j, phase, distance_mod)
                kept.append((c.index, c.date(k)))
    return [kept[i][0] for i in detect((t for _, t in kept), literal=True)]


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--phase", type=int, default=124)
    ap.add_argument("--commands", type=int, default=1600)
    args = ap.parse_args()
    for word in ("0"*11, "0"*10+"1"):
        print(word, example("001", word, args.commands, args.phase, 0))
