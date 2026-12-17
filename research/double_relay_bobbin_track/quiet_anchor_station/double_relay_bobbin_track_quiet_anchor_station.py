"""Fixed-site 01 receiver for one chosen Anchor visit.

The upper strip is preserved from the target tap east. The appointment
depends on the command history before the visit. This is a family of
finite preparations with no common capture time guarantee.
"""

from dataclasses import dataclass
from typing import NamedTuple

from research.double_relay_bobbin_track.quiet.double_relay_bobbin_track_quiet import age, number
from research.double_relay_bobbin_track.quiet_anchor.double_relay_bobbin_track_quiet_anchor import offset, trace
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row
from research.track.beacon.track_beacon import distance, walk
from research.watch.ray.watch_ray import FINISH, Reader, bits, hop, key


@dataclass(frozen=True)
class Install:
    k: int
    history: tuple
    report: int
    reader: Reader

    @property
    def contact(self):
        return self.reader.depth, self.reader.origin(0)+1+self.reader.depth

    @property
    def shift(self):
        return self.reader.origin(0)+1+distance(self.k+2)

    @property
    def due(self):
        return self.reader.deadline(0)+1

    def cone(self):
        """Return all cells needed through the finite detector replay."""
        margin = self.due+65
        pos = self.reader.origin(0)+1
        west = self.reader.rail(0, margin+pos)
        east = bits(self.reader.initial, self.reader.initial.bit_length())
        data = (west[::-1]+east).translate(bytes.maketrans(b"\0\1", b"01")).decode()
        return Row(data, -margin)


def prepare(word, visits, *, rules=("",)*8, loss=lambda i: 0):
    """Prepare from prefix command reads and strict past upper pairs."""
    tape = encode(word)
    if visits < 0 or len(rules) != 8:
        raise ValueError("need a nonnegative visit and eight rules")
    missed = tuple(loss(i) for i in range(visits+1))
    if min(missed) < 0:
        raise ValueError("negative missed slot count")
    history = []
    k = elapsed = 0
    extent = len(tape)
    for q in trace(word, visits, rules=rules, loss=missed.__getitem__):
        history.append((q.tick, q.site, q.high))
        for c in q.commands:
            history.append((c.tick, c.site, c.high))
            elapsed += ((1 if c.high else 3) << k) + (number(c.written) << (extent+1))
            extent += len(c.written)
            k += 1
    report = elapsed + ((offset(k) + 8*(visits+sum(missed))) << k)
    n = report + (1 << (k+2))
    d = distance(k+2)
    if not n % 2 or d >= 128:
        raise ValueError("expected odd capture on the retained strip")
    initial = walk(3, age(0, tape))
    packed = sum(((initial >> i) & 1) << (d-i) for i in range(d+1))
    x, path = packed, []
    for _ in range(n):
        path.append(key(x))
        x = hop(x)
    reader = Reader(0, (0,), packed, 0, tuple(path), 0, (), FINISH, "")
    return Install(k, tuple(history), report, reader)


class Result(NamedTuple):
    commands: int
    report: tuple
    capture: tuple
    due: int
    first: int | None
    forced: int | None


def replay(spec, backend="auto"):
    """Sample the actual earlier probes and both detector trajectories."""
    row = spec.cone()
    t, a = spec.contact
    windows = [(u, i+spec.shift, 1) for u, i, _ in spec.history]
    windows.extend(((spec.report, a-t+spec.report, 1), (t, a, 1)))
    _, values = sample(row, windows, backend)
    if values[:-2] != [str(int(b)) for _, _, b in spec.history]:
        raise AssertionError("previously received bits changed")
    v, c = map(int, values[-2:])
    if v == c:
        raise AssertionError("contact did not complement the opening")
    _, fired = first(row, "01", spec.due+64, backend)
    _, forced = first(row, "01", spec.due+64, backend, flip=(t, a))
    if (fired, forced) != ((spec.due, None) if v else (None, spec.due)):
        raise AssertionError((v, c, fired, forced, spec.due))
    return Result(spec.k, (spec.report, a-t+spec.report, v), (t, a, c),
                  spec.due, fired, forced)


def main():
    for w, j in (("0", 0), ("", 0), ("0", 1), ("1", 1)):
        spec = prepare(w, j)
        print(repr(w), j, replay(spec))


if __name__ == "__main__":
    main()
