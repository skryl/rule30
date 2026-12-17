"""Two distinct Queue commands and a stationary detector on all tapes up to length two.

The encoder never consults a source trajectory. The reference interpreter
and its launch addresses are used only for independent comparisons.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import evolve, header, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head.sentry.watch_head_sentry import CORE, spacer
from research.watch_head.siren.watch_head_siren import LEFT
from research.watch.program.watch_program import STABLE


PROGRAM = Program(("1", "0"))
PERIOD = 4
PREFIX = 0x1AA82
HEADER = int(("1"+header(PROGRAM)+"1")[::-1], 2)
INPUTS = ("", "0", "1", "00", "01", "10", "11")
# Interventions are separate from all ordinary replays.
EDITS = {"write": ("1", 196, 249), "survivor": ("10", 1540, 1586),
         "original": ("01", 12, 65), "late": ("10", 14180, 14217)}


def install(word):
    if len(binary(word)) > 2:
        raise ValueError("the checked family contains at most two input symbols")
    age = launch(0, word)
    high = evolve(HEADER << 17, 1+PERIOD*age)
    fixed = "0"+spacer(CORE+(PREFIX << 28), 45)
    return Row(fixed+f"{high:023b}"[::-1], 1, LEFT)


def reference(word):
    """The first marked command, for checking the result after a replay."""
    for j, (phase, tape) in enumerate(PROGRAM.states(word, 3)):
        if not tape:
            return None
        if phase == 1 and tape[0] == "1":
            return PERIOD*(launch(3*j, tape)-launch(0, word))
    raise AssertionError("source comparison went past the expected launch")


@dataclass(frozen=True)
class Record:
    tape: str
    edit: str | None
    raw: int
    first: int | None
    safe: int | None


def replay(word, edit=None, backend="auto"):
    """Scan the same two sites every tick. A finite replay checks the Lean certificates."""
    row = install(word)
    flip = None
    if edit is not None:
        if edit not in EDITS or EDITS[edit][0] != word:
            raise ValueError("no such diagnostic on this tape")
        _, t, j = EDITS[edit]
        flip = t, j

    # The horizon belongs only to this finite cross-check. No timestamp,
    # stored tape length or reference observation enables the detector.
    horizon = 18300
    engine, cells = sample(row, [(t, 0, 29) for t in range(horizon+1)], backend, flip=flip)
    first = next((t for t, x in enumerate(cells) if x[:2] == "01"), None)
    raw = next(t for t, x in enumerate(cells) if x[25:29] == "0110")
    safe = next((t for t in range(0, first or len(cells), 10)
                 if int(cells[t][1:14][::-1], 2) in STABLE), None)
    assert (first is None) != (safe is None)
    if not edit:
        marked = reference(word)
        assert (marked is None) == (first is None)
        assert marked is None or marked < first
    return engine, Record(word, edit, raw, first, safe)


def check_writes(backend="auto"):
    """Read both sides of each tap contrast directly from the orbit."""
    trials = (("1", 53, 33, 49), ("10", 46, 257, 385), ("10", 37, 2521, 3545))
    for word, ray, earlier, actual in trials:
        row = install(word)
        windows = [(PERIOD*n, PERIOD*n+ray, 69-ray) for n in (earlier, actual)]
        _, (a, b) = sample(row, windows, backend)
        assert a[0] != b[0] and a[1:] == b[1:]
        yield word, PERIOD*actual, PERIOD*actual+ray, int(b[0])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    for w in INPUTS:
        print(*replay(w, backend=args.backend), "source mark", reference(w))
    if args.diagnostic:
        for e, (w, _, _) in EDITS.items():
            print(*replay(w, e, args.backend))
        for entry in check_writes(args.backend):
            print("tape, tick, site, new value", *entry)
