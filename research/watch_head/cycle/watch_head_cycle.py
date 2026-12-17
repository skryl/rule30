"""A generated first mark and a productive silent loop under one stationary alarm."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import evolve, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary, words
from research.watch_head.sentry.watch_head_sentry import CORE, spacer
from research.watch_head.siren.watch_head_siren import LEFT
from research.watch.program.watch_program import STABLE


PROGRAM = Program(("10", "00"))
INPUTS = tuple(words(2))
PREFIX = 0x4F6FE
RAY = 57
HORIZON = 29140  # Numerical check only.


def install(word):
    if len(binary(word)) > 2:
        raise ValueError("the verified family is limited to two input symbols")
    low = "0"+spacer(CORE + (PREFIX << 28), 47)
    high = evolve(1 << 16, 1 + launch(0, word))
    return Row(low + f"{high:017b}"[::-1], 1, LEFT)


def command(word):
    """External comparison only. Return the first marked-phase opening, if reached."""
    for phase, tape in PROGRAM.states(word, 1):
        if phase == 1:
            return launch(3, tape) - launch(0, word), tape
    return None, ""


@dataclass(frozen=True)
class Trace:
    word: str
    edit: bool
    raw: int
    first: int | None
    safe: int | None


def replay(word, edit=False, backend="auto"):
    row = install(word)
    flip = None
    if edit:
        t, tape = command(word)
        if not tape:
            raise ValueError("the second command must have a data symbol")
        flip = (t, t + RAY)

    engine, cells = sample(row, ((t, 0, 29) for t in range(HORIZON + 1)), backend, flip=flip)
    first = next((t for t, x in enumerate(cells) if x[:2] == "01"), None)
    safe = next((t for t in range(0, first or len(cells), 10)
                 if int(cells[t][1:14][::-1], 2) in STABLE), None)
    raw = next(t for t, x in enumerate(cells) if x[25:29] == "0110")
    if (first is None) == (safe is None):
        raise AssertionError("missing or inconsistent decision certificate")
    return engine, Trace(word, edit, raw, first, safe)

def tap(word, backend="auto"):
    """Compare one actual cell of the moving band with the head of the second command."""
    row = install(word)
    t, tape = command(word)
    if t is None:
        return None
    _, (bits,) = sample(row, [(t, t + RAY, 9)], backend)
    if bits[-2:] != "10" or (tape and bits[0] != tape[0]):
        raise AssertionError("header or head mismatch")
    return t, t + RAY, bits[0]


def check_loop(pairs):
    """Reference launch ages. The Lean result covers every pair."""
    if pairs < 0:
        raise ValueError("negative number of pairs")
    states = PROGRAM.states("10", 2 * pairs)
    for i in range(pairs):
        assert next(states) == (0, "10")
        assert next(states) == (1, "010")
        a = launch(6*i, "10") - 39
        b = launch(6*i+3, "010") - 39
        assert (a, b) == (39 * 64**i - 39, 2472 * 64**i - 39)
        yield a, b


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    for w in INPUTS:
        print(*replay(w, backend=args.backend), "tap", tap(w, args.backend))
    print("Launch pairs on 10", list(check_loop(4)))
    if args.diagnostic:
        for w in INPUTS:
            if command(w)[1]:
                print(*replay(w, True, args.backend))
