"""Independent finite FIFO check of Spark's source. No Rule 30 time bound."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.rule30.rule30 import Program

PROGRAM = Program(("10", "", "", "01"))


@dataclass(frozen=True)
class Trace:
    commands: int
    writes: int
    period: int | None
    repeated_state: tuple[int, str] | None


def source(k, m):
    if k < 1 or not 3*k <= m <= 4*k:
        raise ValueError("require k >= 1 and 3k <= m <= 4k")
    return "10"*m+"01"*(6*k-m)


def trace(k, m):
    """Stop at the first empty tape or an exact repeat, including the phase."""
    first = {}
    writes = 0
    word = source(k, m)
    phase = 0
    while word:
        if (phase, word) in first:
            return Trace(len(first), writes, len(first)-first[phase, word], (phase, word))
        first[phase, word] = len(first)
        append = PROGRAM.rules[phase] if word[0] == "1" else ""
        writes += bool(append)
        word = word[1:]+append
        phase = (phase+1) % len(PROGRAM.rules)
    return Trace(len(first), writes, None, None)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("k", type=int)
    p.add_argument("m", type=int)
    print(trace(**vars(p.parse_args())))
