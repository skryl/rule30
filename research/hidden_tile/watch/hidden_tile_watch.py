"""A fixed all-tick alarm for a generated mark in one cyclic tag family."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.hidden_tile.overview.hidden_tile import WORDS, calibration
from research.hidden_tile.adder.hidden_tile_adder import install as adder
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary

PRE = "00000100"
MADE = "01000000"
GROW = "00000001"
PROGRAM = Program(("0", "100", "0", "1", "", MADE, "", GROW * 2))
MARK = 6
DETECTOR = "1111111000100011100001100011000101"


def word(n, a, b, c):
    if not isinstance(n, int) or n < 0 or any(k not in (0, 1) for k in (a, b, c)):
        raise ValueError("a nonnegative block count and three bits are required")
    return PRE * n + "".join(str(int(k)) for k in (a, b, c))


def install(tape):
    """Use only the input length and three input labels. Never run the CTS here."""
    if len(binary(tape)) < 3 or tape[:-3] != PRE * (len(tape) // 8):
        raise ValueError("expected (00000100)^n followed by three bits")
    triples = len(tape) // 8 + 2
    upper = adder(triples, *map(int, tape[-3:]))
    patch = calibration(triples) + WORDS[0][-2:] + upper.data
    return Row(patch, -4 * (68 * triples + 32) - 8, "10", WORDS[0])


@dataclass(frozen=True)
class Source:
    even: bool
    generated_head: bool
    marks: tuple[int, ...]
    size: int


def source(tape, turns=12):
    """Replay the reference cyclic tag program independently of the seed."""
    if turns < 0:
        raise ValueError("negative turn count")
    n = len(tape) // 8
    stop = 16 * n + 8 + 8 * turns
    events = []
    even = generated = False
    for k, (phase, queue) in enumerate(PROGRAM.states(tape, stop)):
        if phase == MARK and queue.startswith("1"):
            events.append(k)
        if k == 8 * n + 2:
            even = len(queue) % 2 == 0
        if k == 16 * n + 3:
            generated = queue.startswith("1")
    if tape.endswith("011") and queue != GROW * (turns + 2):
        raise AssertionError(("growing source", queue))
    return Source(even, generated, tuple(events), len(queue))


@dataclass(frozen=True)
class Result:
    labels: str
    source: Source
    hits: tuple[int, ...]
    sum_cleared: tuple[int, ...]
    command_raised: tuple[int, ...]


def _hits(rows):
    return tuple(t for t, bits in enumerate(rows) if bits.startswith(DETECTOR))


def replay(n, a, b, c, extra=68, backend="auto", *, scalar=False):
    """Read the stationary detector on every tick. Edits use independent copies."""
    if extra < 0:
        raise ValueError("extra ticks must be nonnegative")
    tape = word(n, a, b, c)
    row = install(tape)
    t = 68 * (n + 2)
    horizon = t + 32 + extra
    windows = [(u, -7, 39) for u in range(horizon + 1)]
    name, rows = sample(row, windows, backend)
    if scalar:
        for u, bits in enumerate(row.cone(-7, 31, horizon)):
            if tuple(map(int, rows[u])) != bits:
                raise AssertionError(("independent cone", tape, u))
    original = _hits(rows)
    timing = tuple(u for u, bits in enumerate(rows) if bits.startswith("1111111"))
    s, d = rows[t + 11][38], rows[t + 23][35]
    script = source(tape)
    visits = tuple(16 * n + 6 for _ in original)
    if (s == "1", d == "1", visits) != (script.even, script.generated_head, script.marks):
        raise AssertionError(("source coupling", tape, s, d, visits, script))
    expected = (t + 32,) if script.marks else ()
    if timing != (t + 32,) or original != expected:
        raise AssertionError(("ordinary detector", tape, timing, original, expected))

    def check_edit(u, i, old, new):
        if old == new:
            return original
        return _hits(sample(row, windows, backend, flip=(u, i))[1])

    cleared = check_edit(t + 11, 31, s, "0")
    raised = check_edit(t + 23, 28, d, "1")
    if cleared or raised != (() if c else (t + 32,)):
        raise AssertionError(("diagnostics", tape, cleared, raised))
    return name, Result(tape[-3:], script, original, cleared, raised)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--blocks", type=int, default=3)
    parser.add_argument("--extra", type=int, default=68)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--scalar", action="store_true")
    args = parser.parse_args()
    for labels in product(range(2), repeat=3):
        runner, data = replay(args.blocks, *labels, args.extra, args.backend, scalar=args.scalar)
        print(runner, data)
