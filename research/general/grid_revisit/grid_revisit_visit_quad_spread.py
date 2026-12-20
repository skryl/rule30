"""Observe a computed Rule 30 cell feeding three later register operations."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_visit_quad as quad
from research.general.grid_revisit import grid_revisit_visit_quad_pulse as pulse
from research.general.grid_revisit import grid_revisit_visit_three as three
from research.general.grid_revisit.grid_revisit_visit import Q
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def boundary(u):
    return 16 + 56*(8193+u)


def install(u, h, b, c):
    """Load an unspent count, an independent marker H, and two operands."""
    if min(u, h, b, c) < 0 or max(h, b, c) > 1:
        raise ValueError("use a nonnegative count and three bits")
    tail = quad.install(2, b, c, 1, 0).data[::-1]
    header = 0xF67F if h else 0xF47F
    data = pulse.unscan(Q[:8], tail)[::-1] + f"{0x3e28:014b}"*(4*(8193+u)) + f"{header:016b}"
    return Row(data, 1-len(data))


@dataclass(frozen=True)
class Report:
    value: int
    registers: tuple[str, ...]
    pulses: int
    marker: int


def replay(u=0, h=0, b=1, c=0, *, flip=False, backend="auto"):
    row = install(u, h, b, c)
    n = boundary(u)
    t = 3*three.PERIOD
    reads = [(k, k-n-41, 4) for k in range(8, t+9, three.PERIOD)]
    reads.insert(1, (54, 54-n-39, 1))
    reads += [(t+j, t+j-n+1, 2) for j in range(36*(1+u)+12)]
    order = sorted(enumerate(reads), key=lambda pair: pair[1][0])
    edit = reads[1][:2] if flip else None
    engine, values = sample(row, [w for _, w in order], backend, flip=edit)
    raw = [""]*len(values)
    for (i, _), v in zip(order, values):
        raw[i] = v
    bit = int(raw.pop(1))
    trace = "".join(str(min(2, int(w, 2))) for w in raw[4:])
    count = 0
    while trace.startswith(Q, 12*count):
        count += 1
    hits = [i for i, prefix in enumerate(pulse.TRACES) if trace.startswith(prefix, 12*count)]
    if len(hits) != 1:
        raise RuntimeError("missing marker")
    return engine, Report(bit, tuple(s[::-1] for s in raw[:4]), count, hits[0])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--input", metavar="HBC", default="010")
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--flip", action="store_true", help="invert the generated cell at tick 54")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if len(args.input) != 3 or set(args.input)-{"0", "1"}:
        parser.error("expected three input bits HBC")
    engine, obs = replay(args.extra, *map(int, args.input), flip=args.flip, backend=args.backend)
    print("runner", engine)
    print("C at tick 54", obs.value, "edited" if args.flip else "unchanged")
    for i, reg in enumerate(obs.registers):
        print(f"tick {8+three.PERIOD*i:>7}  B C D E  {' '.join(reg)}")
    print("remaining pulses", obs.pulses, "terminal marker", obs.marker)


if __name__ == "__main__":
    main()
