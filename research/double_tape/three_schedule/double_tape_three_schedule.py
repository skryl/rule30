"""Run two-counter machines with a repeating register-access schedule."""
from argparse import ArgumentParser
from dataclasses import dataclass
from typing import Sequence

from research.double_tape.three_end.double_tape_three_end import CYCLE, hits, install
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Line:
    op: str
    high: tuple[int, int]
    zero: tuple[int, int] = (2, 2)

    def __post_init__(self):
        if self.op not in ("incX", "incY", "decX", "decY"):
            raise ValueError("unknown instruction")
        for pair in self.high, self.zero:
            if len(pair) != 2 or any(q not in (0, 1, 2) for q in pair):
                raise ValueError("two exit labels required")


def stream(schedule: Sequence[Line], x: int, y: int):
    """Load a full pair of exits at each step, independently of the live label."""
    if not schedule or min(x, y) < 0:
        raise ValueError("nonempty schedule and natural counters required")
    a = [x, y]
    for _ in range(max(x, y)+3):
        for line in schedule:
            r = int(line.op.endswith("Y"))
            up = line.op.startswith("inc")
            yield (*(line.high if up or a[r] else line.zero), 2)
            a[r] = a[r] + 1 if up else max(0, a[r]-1)


def run(schedule: Sequence[Line], x: int, y: int, q: int = 0, backend="auto"):
    """Return the row, all raw label readings and the detector dates."""
    program = list(stream(schedule, x, y))
    row = install(program, q, backend)
    ticks = len(program)*CYCLE
    _, windows = sample(row, [(i*CYCLE, -2, 10) for i in range(len(program)+1)], backend)
    readings = [0 if w[0] == "0" else 1+int(w[9]) for w in windows]
    return row, readings, hits(row, 2, ticks+CYCLE)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    args = parser.parse_args()
    # A zero of X arms the Y test. Halting requires the other register
    # to be positive and the physical label to have been armed.
    pair = [Line("decX", (0, 0), (1, 1)), Line("decY", (0, 2), (0, 0))]
    row, labels, reports = run(pair, args.x, args.y)
    print(f"{len(row.data)} sites, labels {labels}")
    print(f"First halt at tick {reports[0]}" if reports else "No halt")
