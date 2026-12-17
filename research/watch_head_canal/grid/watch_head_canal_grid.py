"""A fixed-stride bank of ordinary Rule 30 inputs with a common detector.

The full displacement needs a symbolic ray calculation. The optional
short board keeps the stride and the phase and permits direct replay.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import evolve, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, SAFE, WALL, verify_safe
from research.watch_head.sentry.watch_head_sentry import tick

PROGRAM = Program(("0", "1", "1"))
CAP = 23992
STRIDE = 533
DETECTOR = "000111"


def tape(word):
    return "".join("100100"+("100" if b == "0" else "010")
                   for b in binary(word))


def delay(m):
    return 1 << max(0, 36*m-7)


def field(x):
    if x <= 7:
        return COLUMNS[(7-x) % STRIDE] >> 8 & 1
    return CAP >> (x-8) & 1


def patch(word, *, compact=False):
    """Sparse representation of just the independent input sites."""
    displacement = 1 if compact else delay(len(word))
    return {-STRIDE*(displacement+i)-5: int(b)
            for i, b in enumerate(binary(word))}


@lru_cache(None)
def verify_medium():
    verify_safe()
    if CAP >> 11 != 11 or evolve(11, 2) != 11 or evolve(11, 1) >> 1 != 6:
        raise AssertionError("raw table")
    # Replay the lock from phase 8 until joining the certified phase 0 set.
    possible = {CAP % 2048}
    for p in range(8, 13):
        c = CLOCK >> p & 1
        if not c and any(x & 1 for x in possible):
            raise AssertionError("leaking phase")
        possible = {tick(x | b << 11, c) % 2048
                    for x in possible for b in (0, 1)}
    if not possible <= SAFE:
        raise AssertionError("missing lock")
    for t in range(13):
        phase = (t+8) % 13
        at = lambda i: COLUMNS[i % STRIDE] >> phase & 1
        for i in range(1, STRIDE+1):
            y = at(i+1) ^ (at(i) | at(i-1))
            if y != (COLUMNS[i % STRIDE] >> ((phase+1) % 13) & 1):
                raise AssertionError("medium evolution")
        reference = "".join(str(at(7-j)) for j in range(6))
        if reference == DETECTOR or (t == 5 and reference != "100111"):
            raise AssertionError("detector phases")
    if field(-5):
        raise AssertionError("missing blank data site")


@dataclass(frozen=True)
class Alarm:
    word: str
    writes: int
    command: int | None
    window: tuple[int, int] | None
    first: int | None


def verify(word):
    """Check the ordinary first-difference ray and the exact CTS interval."""
    verify_medium()
    cells = patch(word)
    if any(field(x) for x in cells):
        raise AssertionError("nonblank data site")
    x = max((q for q, b in cells.items() if b), default=None)
    first = None if x is None else -x
    source = tape(word)
    m = len(word)
    states = list(PROGRAM.states(source, 12*m+1))
    if states[9*m] != (0, "".join("00"+b for b in word)):
        raise AssertionError("wrong generated tape")
    command = next((k for k, (p, w) in enumerate(states)
                    if p == 2 and w.startswith("1")), None)
    writes = sum(w.startswith("1") for _, w in states[:command])
    if writes != 3*m:
        raise AssertionError("wrong append count")
    if command is None:
        if x is not None or states[-1][1]:
            raise AssertionError("missing command")
        return Alarm(word, writes, None, None, None)
    if first is None or first % 13 != 5 or command != 9*m+3*word.index("1")+2:
        raise AssertionError("missing first ray")
    age = launch(0, source)
    opening, closing = (2*(launch(3*k, states[k][1])-age)
                        for k in (command, command+1))
    if not opening < first < closing:
        raise AssertionError("outside first marked interval")
    return Alarm(word, writes, command, (opening, closing), first)


def compact_row(word):
    """An ordinary replay with reduced common displacement."""
    cells = patch(word, compact=True)
    start = 8-41*(13*(1+len(word))+5)
    data = "".join(str(cells.get(x, field(x))) for x in range(start, 23))
    return Row(data, start, WALL)


def replay(word, backend="auto"):
    """Every ordinary tick on the short board up to the last trial."""
    row = compact_row(word)
    end = STRIDE*(len(word)+1)+5
    name, values = sample(row, ((t, 0, 6) for t in range(end+1)), backend)
    first = next((t for t, v in enumerate(values) if v == DETECTOR), None)
    expected = None
    for j, b in enumerate(word):
        t = STRIDE*(j+1)+5
        if values[t] != ("100111" if b == "0" else DETECTOR):
            raise AssertionError("wrong contact")
        if b == "1":
            expected = t
            break
    if expected != first:
        raise AssertionError("premature contact")
    return name, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="0010")
    parser.add_argument("--short", action="store_true")
    args = parser.parse_args()
    print(verify(args.word))
    if args.short:
        print("short", *replay(args.word))
