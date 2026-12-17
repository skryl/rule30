"""One-site timing choices for stored two-counter programs.

Replay follows exact Rule 30 suffixes through the selected handoff.
It reports the exponent of the noncanonical wait without expanding it.
See README.md for the infinite Lean result.
"""

import argparse
from dataclasses import dataclass

from research.compass_growth.counter_stored.compass_growth_counter_stored import Deferred, Probe, Read, encode, parse, plan, tick
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.two_ray.overview.two_ray import State, distances, snapshot, validate


def padded(table):
    """An unreachable final HALT makes the label count odd when needed."""
    return tuple(table)+((("halt",),) if len(table) % 2 == 0 else ())


def group(n):
    if n < 0:
        raise ValueError("negative time")
    return "".join("1"+bit for bit in f"{n:b}"[::-1])+"0"


def pack(table, c, n, bit, time=None):
    validate(table, c)
    if bit not in (0, 1):
        raise ValueError("expected bit")
    return str(int(bit))+group(n)+("" if time is None else group(time))+encode(padded(table), c)


def unpack(word, timer=False):
    def take(i):
        val = j = 0
        while i < len(word) and word[i] == "1":
            if i+1 >= len(word):
                raise ValueError("truncated time digit")
            val |= int(word[i+1]) << j
            i += 2
            j += 1
        if not j or i >= len(word):
            raise ValueError("missing time or separator")
        return val, i+1

    if not binary(word):
        raise ValueError("missing bit")
    n, pos = take(1)
    time, pos = take(pos) if timer else (None, pos)
    table, c = parse(word[pos:])
    if pack(table, c, n, int(word[0]), time) != word:
        raise ValueError("noncanonical or unpadded record")
    return table, c, n, int(word[0]), time


@dataclass(frozen=True)
class Visit:
    tick: int
    remaining: int | Deferred
    probe: Probe
    read: Read


@dataclass(frozen=True)
class Patch:
    """Only the exact moving suffix used by the first n+1 decisions is kept."""

    n: int
    time: int | None
    width: int
    bits: int
    period: int
    position: int
    ordinary: int

    @property
    def depth(self):
        return self.bits.bit_length()-1

    @property
    def suffix(self):
        return f"{self.bits:b}"[::-1]

    def probe(self, elapsed):
        if elapsed < 0:
            raise ValueError("negative tick")
        suffix = f"{evolve(self.bits, elapsed % self.period):b}"[::-1]

        def read(h):
            if not -self.depth <= h.ray <= 0:
                raise ValueError("address outside observed suffix")
            return suffix[self.depth+h.ray:]

        return Probe(self.width+2*elapsed, read)

    def timer_row(self, limit=10_000_000):
        """Materialize the complete finite timer patch when it fits."""
        if self.time is None or self.width > limit:
            raise ValueError("need a timer patch within the requested width limit")
        data = "1"+"0"*(self.width-self.depth-1)+self.suffix
        return Row(data, self.time+self.depth-self.width)

    def trace(self):
        """Exact fixed-origin samples. The far edge is outside all these cones."""
        if self.time is None or self.width-self.depth <= 2*self.time:
            raise ValueError("need a timer patch with a clear interval")
        tip = Row(self.suffix, self.time)
        _, values = sample(tip, [(i, 0, 1) for i in range(self.time+1)], "python")
        return "".join(values)

    def visits(self):
        """Skip pure countdown ticks. The decoder receives only the current crop."""
        elapsed, remaining = 0, 1
        for i in range(self.n+1):
            if isinstance(remaining, Deferred) or remaining <= 0:
                raise AssertionError("early timing divergence")
            elapsed += remaining
            probe = self.probe(elapsed)
            remaining, read = tick(0, probe)
            yield Visit(elapsed, remaining, probe, read)
            elapsed += 1


def install(word, timer=False):
    """Prepare the chosen handoff without evaluating future machine states."""
    table, c, n, bit, time = unpack(word, timer)
    slack = n if time is None else max(n+1, time.bit_length(), 1)
    launch = plan(table, c, 1 << (4*slack))
    index = launch.address.radix.bit_length()-2+2*n
    active, _, depth = distances(index+3)[-3:]
    bits = int(f"{snapshot(launch.date, index+3):0{depth+1}b}"[::-1], 2)
    if time is None:
        # The marker suffix through distance active returns after 2**(index+1).
        # Each extra arbitrary cell can at most double that return time.
        position = -active-1
        bits ^= bit << (depth+position)
        period = 1 << (index+1+depth-active)
        ordinary = 0
    else:
        position = time
        ordinary = bits & 1
        bits = (bits & ~1) | bit
        # The only deviation in this crop is its leftmost site. Its XOR
        # difference persists, so the entire canonical period still works.
        period = 1 << (index+3)
    return Patch(n, time, 2*launch.date, bits, period, position, ordinary)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="select handoff n to n+1")
    parser.add_argument("--time", type=int, help="also read the bit at stationary site 0")
    args = parser.parse_args()
    table = (("decX", 0, 0),)
    for bit in (0, 1):
        record = pack(table, State(0, 1, 0), args.n, bit, args.time)
        patch = install(record, args.time is not None)
        print("bit", bit, "ordinary", patch.ordinary, "site", patch.position)
        if args.time is not None:
            print("origin", patch.trace())
        for i, visit in enumerate(patch.visits()):
            print(i, visit.tick, visit.read.gate.state, "gate", visit.read.gate.bit,
                  "reload", visit.remaining)
