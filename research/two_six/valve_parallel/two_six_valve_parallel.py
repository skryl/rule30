"""Nearest-neighbor occurrence clock on a moving Rule 30 probe.

Each of the k stages has three bits. A carry travels upward and a
ready bit travels downward, one stage per tick. Only stage zero sees
the current event. The output is immediate even on irregular inputs.
"""

from argparse import ArgumentParser
from dataclasses import dataclass, field
from typing import NamedTuple

from research.two_ray.overview.two_ray import State
from research.two_six.valve_learn.two_six_valve_learn import Reader
from research.two_six.valve_loader.two_six_valve_loader import compile_row
from research.two_six.valve_pipe.two_six_valve_pipe import CHUNK, columns, snapshot


class Line(NamedTuple):
    digits: int = 0
    up: int = 0
    down: int = 0


def tick(level, line, event):
    """One synchronous update using only the old neighboring bits."""
    if not level:
        return line, bool(event)
    digits, up, down = line
    mask = (1 << level)-1
    above = (down >> 1) | (1 << (level-1))
    output = event and digits & above & 1
    feed = ((up << 1) & mask) | int(event)
    new = digits ^ feed
    return Line(new, digits & feed, new & above), bool(output)


def sweep(level, line, events, size):
    """Pack the same updates vertically, bit zero is the first event.

    The input, digit and carry columns run from old to new state.
    Prefix xor implements successive toggles of one digit. A reverse
    pass computes the readiness columns. The final bit of each state
    column is the latch value at the next block boundary.
    """
    if size <= 0:
        raise ValueError("empty observation block")
    mask = (1 << size)-1
    if not level:
        return line, events & mask
    full = (mask << 1) | 1
    feed = events & mask
    digits = []
    final_digits = final_up = final_down = 0
    for i in range(level):
        d = (feed << 1) | ((line.digits >> i) & 1)
        j = 1
        while j <= size:
            d ^= (d << j) & full
            j *= 2
        digits.append(d)
        up = (((d & feed) << 1) & full) | ((line.up >> i) & 1)
        final_digits |= (d >> size) << i
        final_up |= (up >> size) << i
        feed = up & mask
    ready = full
    for i in reversed(range(level)):
        if not i:
            output = events & digits[0] & ready & mask
        ready = (digits[i] & (ready << 1)) | ((line.down >> i) & 1)
        final_down |= (ready >> size) << i
    return Line(final_digits, final_up, final_down), output


@dataclass
class Divider:
    site: int
    level: int
    anchor: int
    state: Line = field(default_factory=Line)

    def __post_init__(self):
        if self.level < 0 or self.anchor not in (0, 1):
            raise ValueError("invalid clock")

    def block(self, cols, size):
        samples = cols[self.site] >> 1
        events = samples if self.anchor else ~samples
        return sweep(self.level, self.state, events, size)

    def first(self, cols, size):
        """Observe the first output of a block without committing it."""
        _, hits = self.block(cols, size)
        return (hits & -hits).bit_length() if hits else None

    def advance(self, cols, size):
        self.state, hits = self.block(cols, size)
        return bool(hits >> (size-1))


def experiment(level, ticks, halt=False):
    """Check a clock against the serial divider on real moving samples."""
    if level < 0 or ticks < 1:
        raise ValueError("invalid experiment")
    row = compile_row((("halt",),) if halt else (("incX", 0),), State(0, 0, 0))
    track = Reader(row, level+1)
    for _ in range(level+1):
        j = track.discover()
    row = track.row
    detector = Divider(j, level, row.read(j))
    total = 0
    elapsed = 0
    count = 0
    while elapsed < ticks:
        n = min(ticks-elapsed, CHUNK)
        cols = columns(row, n+1)
        detector.state, hits = detector.block(cols, n)
        total += hits.bit_count()
        events = cols[j] >> 1
        if not detector.anchor:
            events = ~events
        count += (events & ((1 << n)-1)).bit_count()
        if total != count >> level:
            raise AssertionError("occurrence count mismatch")
        while hits:
            first = hits & -hits
            if (elapsed+first.bit_length()) % (1 << (level+1)):
                raise AssertionError("early pulse")
            hits ^= first
        elapsed += n
        row = snapshot(cols, n)
    if total != ticks >> (level+1):
        raise AssertionError("missed pulse")
    return j, total


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--level", type=int, default=10)
    parser.add_argument("--ticks", type=int, default=65536)
    parser.add_argument("--halt", action="store_true")
    args = parser.parse_args()
    j, total = experiment(args.level, args.ticks, args.halt)
    print("depth", j, "stages", args.level, "latches", 3*args.level+1,
          "ticks", args.ticks, "pulses", total)


if __name__ == "__main__":
    main()
