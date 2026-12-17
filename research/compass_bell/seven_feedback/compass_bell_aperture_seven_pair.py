"""Evaluate all binary truth tables on two generated cells."""

from argparse import ArgumentParser
from itertools import product

from research.compass_bell.seven_feedback.compass_bell_aperture_seven_feedback import control, mount, read_time
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PROGRAMS = (
    0x7cbf97fa97fbbf, 0x7f5d2ffeefbfbf, 0x4bfd7fecbffbbf, 0x7effaef97ddfff,
    0x6f5bbfe5ffbfbf, 0x6eeeffae97fbbf, 0x57fb5eeffdebff, 0x1277ffeaeffbbf,
    0x5277ffeaeffbbf, 0x17fb5eeffdebff, 0x65ff77fa97fbbf, 0x6fbbe5feefbfbf,
    0x57a4effd5febff, 0x7bfd7fecbffbbf, 0x245e5ffeefbfbf, 0x7bff97fa97fbbf,
)


def encode(n, gate, a, b):
    if gate not in range(16):
        raise ValueError("expected a four-bit truth table")
    return mount(n, a, b, control(n, 55, PROGRAMS[gate]))


def evaluate(gate, u, v):
    return (gate >> (u+2*v)) & 1


def replay(n, gate, a, b, backend="auto"):
    row = encode(n, gate, a, b)
    t = read_time(n)
    windows = [(j, 0, 2) for j in range(t+65)]
    windows.insert(t+1, (t, -64, 130))
    _, values = sample(row, windows, backend)
    snapshot = values.pop(t+1)
    pair = (int(snapshot[66]), int(snapshot[81]))
    if pair != (int(not a or b), int(a == b)) or "01" in values[:t]:
        raise AssertionError(("wrong entrance", n, gate, a, b))
    first = next((j for j, s in enumerate(values) if s == "01"), None)
    for u, v in product(range(2), repeat=2):
        data = list(snapshot)
        data[66], data[81] = str(u), str(v)
        edited = Row("".join(data), -64)
        # The 130-site snapshot contains the full cone for all 65 samples.
        report = ["".join(map(str, pair)) for pair in edited.cone(0, 1, 64)]
        if (u, v) == pair and report != values[t:]:
            raise AssertionError("unedited cone disagrees with full run")
        saw = next((j for j, s in enumerate(report) if s == "01"), None)
        if saw != (55 if evaluate(gate, u, v) else None):
            raise AssertionError((n, gate, a, b, u, v, saw))
    return pair, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=0)
    parser.add_argument("--gate", type=lambda x: int(x, 0))
    args = parser.parse_args()
    for op in range(16) if args.gate is None else [args.gate]:
        print(f"{op:x}", [replay(args.n, op, a, b) for a, b in product(range(2), repeat=2)])
