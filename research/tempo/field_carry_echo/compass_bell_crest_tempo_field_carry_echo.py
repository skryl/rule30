"""Read all operand and mark events from four 11-tick windows on one Rule 30 cell."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.tempo.field_carry_lilt import compass_bell_crest_tempo_field_carry_lilt as lilt
from research.tempo.field_carry_peal.compass_bell_crest_tempo_field_carry_peal import deck

PERIOD = lilt.PERIOD


def discrepancies(history, stop, turns):
    """All occurrence-bit disagreements with a delayed copy, checked at every tick."""
    lag = PERIOD*turns
    now = {t for t in history if lag+10 <= t < stop}
    earlier = {t+lag for t in history if t+lag < stop}
    return now ^ earlier


def reports(history, stop):
    """A one-turn change one or two turns ago, followed by two missing occurrences."""
    seen = set(history)
    recent = discrepancies(history, stop, 1)
    candidates = {t+delay for t in recent for delay in (PERIOD, 2*PERIOD)}
    return tuple(sorted(t for t in candidates if t < stop and t not in seen and t-PERIOD not in seen))


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    changes: tuple
    selectors: str
    zeros: tuple
    data: tuple
    marks: tuple


def replay(word, *, extra=1, edit=None, backend="auto"):
    """edit=(data index, toggle first, toggle second) is an independent intervention."""
    if edit is not None:
        n, e, f = edit
        if not 0 <= n < len(word):
            raise ValueError("data index outside the word")
        edit = (3*n+5, e, f)
    run = lilt.replay(word, extra=extra, edit=edit, backend=backend)
    turns = len(run.selectors)
    stop = PERIOD*(turns-1)+41000
    history = run.history
    zeros = tuple(sorted(discrepancies(history, stop, 1)))
    data = tuple(sorted(discrepancies(history, stop, 3)))
    marks = reports(history, stop)
    operands = (deck(word)+"100"*turns)[:turns]
    if edit is not None:
        k, e, f = edit
        operands = operands[:k]+str(int(operands[k]) ^ e ^ f)+operands[k+1:]
    expected_zeros = tuple(PERIOD*i+9228 for i in range(1, turns) if operands[i] == "0")
    expected_data = tuple(PERIOD*(i+j)+9228 for i in range(5, turns, 3)
                          if operands[i] == "1" for j in range(3) if i+j < turns)
    if zeros != expected_zeros or data != expected_data:
        raise AssertionError(("wrong unphased data", zeros, data))
    if tuple(t+31291 for t in marks) != run.reports:
        raise AssertionError(("wrong unphased reports", marks, run.reports))
    return Result(run.backend, run.cells, run.changes, run.selectors, zeros, data, marks)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--extra", type=int, default=1)
    parser.add_argument("--edit", type=int, nargs=3, metavar=("BIT", "FIRST", "SECOND"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.word, extra=args.extra, edit=args.edit, backend=args.backend))
