"""Program and replay the two-pass, 22-cell Rule 30 stations in LINK.md."""

from dataclasses import dataclass

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from .ring_scan import scan, text

# Index = bit for zero high inputs + 2 × bit for one + 4 × bit for two.
GATES = ("clear", "nor", "xor", "nand", "and", "xnor", "or", "set")
WORDS = ("01010011", "00010011", "00111011", "01110011",
         "01101011", "00100011", "00011000", "01011000")


@dataclass(frozen=True)
class Slot:
    a: int
    b: int
    c: int
    op: str

    def encode(self):
        a, b, c = self.a, self.b, self.c
        if any(v not in (0, 1) for v in (a, b, c)):
            raise ValueError("expected three binary inputs")
        pins = (1-a, 0, 1-a, 1-a, b, 1-b, b, 1-a, 1-b, a, 1-c, 0, 0, 1)
        return pins + tuple(map(int, WORDS[GATES.index(self.op)]))


def observations(first, second):
    return text(first[13::22]), text(second[13::22]), text(second[21::22])


def execute(program, flips=()):
    """Two exact inverse scans of the closed prefix, with optional edits."""
    first, _ = scan(tuple(b for s in program for b in s.encode()))
    changed = list(first)
    for j in flips:
        if not 0 <= j < len(program):
            raise ValueError("invalid operand address")
        changed[22*j+13] ^= 1
    second, _ = scan(changed)
    return observations(first, second)


DEMO = (Slot(1, 0, 0, "xor"), Slot(1, 1, 0, "and"))


def forward(flip=False, backend="auto"):
    """Sample the full ordinary light cone at the two shorter example dates."""
    data = text(tuple(b for s in DEMO for b in s.encode()))
    row = Row(data[::-1], start=1-len(data))
    windows = [(t, t+1-len(data), len(data)) for t in (32767, 65534)]
    name, (first, second) = sample(row, windows, backend,
                                   flip=(32767, 32767-13) if flip else None)
    return name, observations(first[::-1], second[::-1])


def main():
    if not EXE.is_file():
        raise SystemExit("Run make orbit_fast for direct replay")
    for flip in (False, True):
        name, result = forward(flip)
        assert result == execute(DEMO, (0,) if flip else ())
        print(f"{name} flip={flip} operands={result[0]} xor={result[1]} ports={result[2]}")


if __name__ == "__main__":
    main()
