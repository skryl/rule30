"""An all-tick B75 port. Observe only column two to recover moves.

No clock or requested arrival date enters the reader. Interventions are
optional diagnostics at site four on actual visits to the data gate.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.rule30.rule30 import Row, binary


def board(a=0, right="0"):
    if a not in (0, 1):
        raise ValueError("the input is a bit")
    stock = f"{926851 + 16*a:093b}"[::-1]
    return Row("111010101" + stock, -8, "0111111", right)


@dataclass(frozen=True)
class Visit:
    start: int
    data: int


def visits(column):
    """Every completed 101 followed two ticks later by the inverted bit."""
    binary(column)
    return [Visit(t, int(column[t+5] == "0")) for t in range(len(column)-5)
            if column.startswith("101", t)]


def beats(column):
    """All 110 beats with enough samples to predict their next beat."""
    binary(column)
    return [(t, 16 if column[t+3] == "1" and column[t+6] == "0" else 8)
            for t in range(len(column)-6) if column.startswith("110", t)]


def experiment(row, ticks=100, force=""):
    """Evolve the exact finite cone. Record pre-edit gate bits separately.

    At most the first len(force) marker detections request a one-cell
    replacement. A detection finishes on tick t+2. The change at t+3
    is made before evaluating the next ordinary step.
    """
    if ticks < 0:
        raise ValueError("negative horizon")
    binary(force)
    x = sum(row[i] << (i+ticks) for i in range(-ticks, 6+ticks))
    column = ""
    gates = []
    for t in range(ticks+1):
        offset = ticks - t
        if column.endswith("101"):
            j = offset + 4
            before = x >> j & 1
            after = int(force[len(gates)]) if len(gates) < len(force) else before
            gates.append((t, before, after))
            x ^= (after ^ before) << j
        column += str(x >> (offset+2) & 1)
        x ^= (x >> 1) | (x >> 2)
    return column, gates


def replay(a=0, *, ticks=100, right="0", force=""):
    column, gates = experiment(board(a, right), ticks, force)
    measured = visits(column)
    if [Visit(t-3, b) for t, _, b in gates if t+2 <= ticks] != measured:
        raise AssertionError("echo disagrees with gate bit")
    clock = beats(column)
    if any(u != t+gap for (t, gap), (u, _) in zip(clock, clock[1:])):
        raise AssertionError("clock and column disagree")
    return measured, clock


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("input", type=int, choices=[0, 1], nargs="?", default=0)
    p.add_argument("--ticks", type=int, default=100)
    p.add_argument("--force", default="")
    p.add_argument("--right", default="0")
    args = p.parse_args()
    values, clock = replay(args.input, ticks=args.ticks, force=args.force, right=args.right)
    print("Visits", values)
    print("Beat starts and predicted gaps", clock)


if __name__ == "__main__":
    main()
