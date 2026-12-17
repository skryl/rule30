"""Earliest raw failure of the stationary Chime oscillator and first tag reply."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.tempo.field_carry_chime import compass_bell_crest_tempo_field_carry_chime as chime
from research.general.rule30.rule30 import binary

PERIOD = 447663


def deck(word):
    return "".join("10"+c for c in "0"+binary(word))


def loss(column):
    return next((t for t in range(PERIOD, len(column))
                 if column[t] != column[t-PERIOD]), None)


@dataclass(frozen=True)
class Result:
    cells: int
    source_step: int | None
    first_loss: int | None
    raw_mark: int | None
    first_report: int | None
    turns: int


def replay(word, *, extra=0, backend="auto"):
    if extra < 0:
        raise ValueError("extra turns must be nonnegative")
    controls = deck(word)
    turns = len(controls)+1+extra
    actual = chime.replay(controls, turns, backend=backend)
    t = loss(actual.column)
    source_step = next((i+1 for i, a, b in actual.source if a and b), None)
    raw = actual.marks[0] if actual.marks else None
    report = actual.reports[0] if actual.reports else None
    if t is None:
        if source_step is not None or report is not None or raw is not None:
            raise AssertionError("mark without a lost period")
    elif raw != t+8299 or report != t+47717:
        raise AssertionError(("wrong arrival", t, raw, report))
    return Result(actual.cells, source_step, t, raw, report, turns)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.word, extra=args.extra, backend=args.backend))
