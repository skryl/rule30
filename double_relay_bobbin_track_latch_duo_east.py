"""Literal Duo read windows with independently selected Flare phases.

The CTS clock supplies exact times. The far larger Rule 30 evolution is
not run here. Supply the physical tap distance for an absolute site, or
a residue representative to compute only its phase.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from double_relay_bobbin_track_latch_duo import clock, detect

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
