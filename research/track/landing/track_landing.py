"""A 143-copy read window with every stationary and moving Flare phase.

Compute exact retry times. The external observer's ray offset is left
as an argument because the physical calibration is already astronomical
for the smallest compiled tables. Phase coverage holds for every offset.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.track.uniform.track_uniform import Contact, visits
from research.track.triplet.track_triplet import reports

PITCH = 143


@dataclass(frozen=True)
class Window:
    contact: Contact

    @property
    def stride(self):
        # The Uniform bound is t−4·S·8**i+1 ≤ x ≤ t−1.
        return 35 * (self.contact.tick - self.contact.west + 1)

    def copy(self, slot):
        if not 0 <= slot < PITCH:
            raise ValueError("slot outside 0..142")
        d = self.stride * (24+slot)
        c = self.contact
        return Contact(c.command, c.head, c.tick+d, c.west+d, c.east+d)

    def select(self, phase, ray_offset, *, flare=True):
        """Return the unique slot at a phase, given the ray x=t−offset."""
        if not 1 <= ray_offset <= self.contact.tick - self.contact.west:
            raise ValueError("ray outside proven interval")
        speed, origin = (40, 38) if flare else (1, 0)
        delta = phase + ray_offset - origin - speed*self.contact.tick
        return (delta * pow(speed*self.stride, -1, PITCH) - 24) % PITCH


def example(payload, word, commands, phase, ray_offset):
    found = []
    for visit in visits(payload, word, commands):
        if visit.head != "1":
            continue
        w = Window(visit)
        c = w.copy(w.select(phase, ray_offset))
        found.append((c.command, c.arrival(c.tick-ray_offset)))
    return [found[i][0] for i in reports((t for _, t in found), offset=0)]


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--word", default="00000")
    ap.add_argument("--phase", type=int, default=124)
    ap.add_argument("--commands", type=int, default=320)
    args = ap.parse_args()
    hits = [example("010", args.word, args.commands, args.phase, r)
            for r in range(1, PITCH+1)]
    if not all(h == hits[0] for h in hits):
        raise AssertionError("offset-dependent halt result")
    print(f"Phase {args.phase % PITCH}, reports across all 143 offset residues", hits[0])


if __name__ == "__main__":
    main()
