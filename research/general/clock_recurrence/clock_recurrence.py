"""Finite observations of an indefinitely repeating conditional arithmetic program."""

from argparse import ArgumentParser
from dataclasses import dataclass
from tempfile import TemporaryDirectory

from research.general.clock_pipeline.clock_pipeline import build, extend, instruction, packed


@dataclass(frozen=True)
class Prefix:
    cold: int
    probes: tuple

    def row(self, bit):
        if bit not in (0, 1):
            raise ValueError("expected one input bit")
        return self.cold | (bit << self.probes[0][1])

    def coordinates(self):
        origin = self.probes[0][1]
        return tuple((t, k+t-origin) for t, k in self.probes)

    def replay(self, engine, bit, edit=None):
        """No data or program supplied to the simulator beyond the initial row."""
        ticks = self.probes[-1][0]
        values, _ = packed(engine, self.row(bit), ticks, self.probes, edit)
        return tuple(v & 1 for v in values)


def prefix(engine, stages):
    """Exact suffix of the initial row through the ray of the last sample."""
    row, width, duration = 0, 0, 0
    ends = [(0, 0)]
    for stage in reversed(stages):
        line, date = stage.layout()
        row, width = extend(engine, line, date, row, width)
        duration += date + 313
        ends.append((duration, width))
    return Prefix(row, tuple((duration-t, k) for t, k in reversed(ends)))


def toggle():
    return instruction(["+1"], ["-1"])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=4)
    parser.add_argument("--change", type=int, default=None)
    args = parser.parse_args()
    if args.count < 0 or (args.change is not None and not 0 <= args.change <= args.count):
        parser.error("provide a nonnegative count and a change within the observed interval")
    with TemporaryDirectory() as folder:
        exe = build(folder)
        program = prefix(exe, [toggle()]*args.count)
        print("tick and ordinary site", program.coordinates())
        for bit in (0, 1):
            print("input", bit, "flags", program.replay(exe, bit, args.change))
