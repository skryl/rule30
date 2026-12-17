"""Two physical deliveries from one raw Rule 30 cell.

The generic constructor accepts any upper word. It uses strict history
before launch and a fixed western cable afterwards. A small physical
replay exercises the four independent west and east perturbations.
"""
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.double_relay_bobbin_track.quiet_anchor_bisect.double_relay_bobbin_track_quiet_anchor_bisect import TWO, reduced
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row
from research.watch.ray.watch_ray import BLOCK, FINISH, bits, commands, hop, inverse, key, left_cone, outward, unit, wire


def history(x, n):
    if x < 0 or n < 0:
        raise ValueError("need a nonnegative top word and launch time")
    out = []
    for _ in range(n):
        out.append(key(x))
        x = hop(x)
    return tuple(out)


@lru_cache(maxsize=16)
def _target(blocks, d, size):
    wall = left_cone(commands(blocks-2, ""), size)
    blank = (outward(BLOCK, 12)*blocks+wall)[:size]
    return inverse(((b"\0", b"\0"),)*d+unit(0, 0, FINISH), blank)


@dataclass(frozen=True)
class Fork:
    x: int
    n: int
    d: int

    def __post_init__(self):
        if min(self.x, self.n, self.d) < 0 or (self.n+self.d) % 2:
            raise ValueError("nonnegative parameters and even total motion required")

    @property
    def blocks(self):
        return 2*((self.n+self.d+562)//3)+2

    @property
    def due(self):
        return self.n+self.d+560+30*self.blocks+31

    @property
    def split(self):
        return self.d+230+12*self.blocks

    def west(self, t):
        if not self.n <= t <= self.n+self.d:
            raise ValueError("outside the westbound cable")
        return self.split+self.n-t

    def east(self, t):
        return self.split+t-self.n

    def cone(self):
        """All cells in the finite replay through the deadline plus 64."""
        margin = self.due+65
        size = margin+self.east(0)
        cable = _target(self.blocks, self.d, size)
        left = wire(history(self.x, self.n), cable)
        right = bits(self.x, self.x.bit_length())
        patch = (left[::-1]+right).translate(bytes.maketrans(b"\0\1", b"01")).decode()
        return Row(patch, -margin)


class Outcome(NamedTuple):
    flips: tuple
    signal: int
    first: int | None


class Check(NamedTuple):
    launch: tuple
    cross: tuple
    result: tuple


def replay(spec, t, later, backend="auto"):
    """Check every cable tick, a launch flip and all four later edits."""
    if not spec.n < t <= spec.n+spec.d or later <= t or later < spec.n+spec.d:
        raise ValueError("want launch < split test <= end of cable and an eastern read after both")
    row = spec.cone()
    trace = history(spec.x, later+1)
    raw = trace[spec.n][0]
    windows = []
    for j in range(later+1):
        windows.append((j, spec.east(j), 1, trace[j][0]))
        if spec.n <= j <= spec.n+spec.d:
            windows.append((j, spec.west(j), 1, raw))
    _, got = sample(row, [w[:3] for w in windows], backend)
    if got != [str(w[3]) for w in windows]:
        raise AssertionError("wrong raw east or west trace")
    launch = spec.n, spec.split
    results = []
    for a, b in (None, None), *TWO:
        if a is None:
            flips = (launch,)
            a = b = 1
        else:
            flips = tuple(j for j, on in zip(((t, spec.west(t)), (t, spec.east(t))), (a, b)) if on)
        _, fired = first(row, "01", spec.due+64, backend, flips=flips)
        _, (east,) = sample(row, [(later, spec.east(later), 1)], backend, flips=flips)
        if fired != (spec.due if (raw ^ a) else None) or int(east) != (trace[later][0] ^ b):
            raise AssertionError("fork interference")
        results.append(Outcome(flips, int(east), fired))
    return Check((*launch, raw), (t, spec.west(t), spec.east(t)), tuple(results))


def physical(backend="auto"):
    """The rank-six Bisect fixture with a true westbound cable."""
    for _, _, x, y, install in reduced(3, 6, 22):
        p, t = install.report, install.contact[0]
        spec = Fork(install.reader.initial, p, t+1-p)
        record = replay(spec, t, t+128, backend)
        if record.launch[2] != int((x, y) == (0, 1)):
            raise AssertionError("unexpected corner")
        yield x, y, record


if __name__ == "__main__":
    for x, y, rec in physical():
        print(x, y, rec.launch, rec.cross,
              [(q.signal, q.first) for q in rec.result])
