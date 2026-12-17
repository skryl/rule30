"""Clock-free selective reports in mixed-length stationary five-state loops."""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import accumulate

from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import INITIAL, Loop, _mode, _read, literal
from research.double_tape_pent.flash.double_tape_pent_flash import Installation, LENGTH, cut, detector, lower
from research.double_tape.three_report.double_tape_three_report import WEST
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Mixed:
    row: Row
    starts: tuple[int, ...]

    @property
    def end(self):
        return self.starts[-1]

    def labels(self, *, backend="auto", flips=()):
        """Read the station itself as a cross-check at each pass boundary."""
        windows = [w for t in self.starts for w in _mode(t)]
        it = iter(sample(self.row, windows, backend, flips=flips)[1])
        return [_read(it)[0] for _ in self.starts]

    def events(self, marked=True, *, through=None, flips=()):
        """Compare the selected detectors at every tick without using a schedule."""
        return self.detect(10 if marked else 5, through=through, flips=flips)

    def detect(self, cost, *, through=None, flips=()):
        """Scan the five detector words associated with one chosen cost."""
        if type(cost) is not int or cost not in range(41):
            raise ValueError("expected a cost from zero through forty")
        if through is None:
            through = self.end + 404
        return Installation(self.row, cost, 0).events(through, flips=flips)

    def spectrum(self, *, through=None):
        """Scan the full set of 205 words at every tick on one unedited orbit."""
        if through is None:
            through = self.end + 404
        _natural(through)
        site, width = -5084, 4386+max(LENGTH)+240
        words = tuple(((1 << len(detector(q))) - 1, packed(detector(q))) for q in range(5))
        # Every detector begins with exactly the same 4379 stock cells.
        prefix_mask = (1 << 4379)-1
        prefix = words[0][1] & prefix_mask
        x = packed(cone(self.row, site-through, site+width+through))
        hits = []
        for t in range(through+1):
            part = x >> (through-t)
            for k in range(40, -1, -1):
                if part & prefix_mask == prefix:
                    for q, (mask, code) in enumerate(words):
                        if part & mask == code:
                            hits.append((t, k, q))
                part >>= 6
            x ^= (x >> 1) | (x >> 2)
        return hits

    def pins(self, *, backend="auto", flips=()):
        """Literal pin at site -249 immediately before any same-tick edit."""
        windows = [(t+533, -249, 1) for t in self.starts[:-1]]
        if not windows:
            return []
        return list(map(int, sample(self.row, windows, backend, flips=flips)[1]))


def patch(program, state, *, backend="auto"):
    """Install certified devices with independently chosen costs through forty."""
    program = tuple(program)
    if type(state) is not int or state not in range(5):
        raise ValueError("expected a station state")
    if any(len(p.commands) > 40 for p in program):
        raise ValueError("expected at most forty commands in each pass")
    starts = tuple(accumulate((p.period for p in program), initial=0))
    prefix = lower(program, backend)
    row = Row(prefix+f"{INITIAL[state]:046b}"[::-1], -2-len(prefix), WEST, "0")
    if row.start != cut(starts[-1]):
        raise AssertionError("incorrect stock cut")
    return Mixed(row, starts)


def plan(bits, enabled):
    """Add five neutral rotations exactly to the passes chosen for reporting."""
    for bit, mark in zip(bits, enabled, strict=True):
        if mark not in (0, 1):
            raise ValueError("expected a Boolean mask")
        loop = literal(bit)
        yield Loop(loop.commands + (140453,)*5) if mark else loop


def literals(bits, enabled, state=0, *, backend="auto"):
    return patch(plan(bits, enabled), state, backend=backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="1001")
    parser.add_argument("mask", nargs="?", default="0110")
    parser.add_argument("--state", type=int, choices=range(5), default=0)
    args = parser.parse_args()
    part = literals(map(int, args.bits), map(int, args.mask), args.state)
    print("Patch length", len(part.row.data))
    print("Literal pins", part.pins())
    print("Station labels", part.labels())
    print("Short reports", part.events(False))
    print("Marked reports", part.events())
