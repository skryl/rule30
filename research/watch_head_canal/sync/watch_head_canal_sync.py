"""Ordinary Rule 30 decisions at every reached phase-one boundary."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import evolve, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, WALL
from research.watch_head_canal.grid.watch_head_canal_grid import DETECTOR, STRIDE, field, verify_medium

PROGRAM = Program(("0", "1"))
PERIOD = 26


def tape(word):
    return "".join("1"+b for b in binary(word))


def times(m):
    """Placement depends only on m and the index."""
    a, b, s = 1, 4 << (6*m), 0
    for _ in range(m):
        yield PERIOD*(s+a+b)
        s += 25*a+b
        a *= 64
        b *= 8


def patch(word):
    return {-t: field(-t-20) ^ int(b)
            for t, b in zip(times(len(word)), binary(word), strict=True)}


def medium():
    verify_medium()
    if evolve(11, PERIOD) != 11 or evolve(11, PERIOD-1) >> 1 & 3 != 2:
        raise AssertionError("raw table")
    for t in range(13):
        v = "".join(str(COLUMNS[27-j] >> ((t+8) % 13) & 1) for j in range(6))
        if v == DETECTOR or (not t and v != "100111"):
            raise AssertionError("detector phases")


@dataclass(frozen=True)
class Visit:
    tick: int
    command: int
    writes: int
    bit: str


def verify(word):
    """Cross-check fixed input sites against actual tag states and ages."""
    medium()
    cells = patch(word)
    source = tape(word)
    age = launch(0, source)
    states = iter(PROGRAM.states(source, 3*len(word)))
    result = []
    for i, (x, value) in enumerate(cells.items()):
        p, w = next(states)
        if p != 0 or not w.startswith("1"):
            raise AssertionError("missing prior append")
        p, w = next(states)
        command = 2*i+1
        if p != 1 or w[0] != word[i] or w[0] != str(value ^ field(x-20)):
            raise AssertionError("wrong marked phase")
        t = PERIOD*(launch(3*command, w)-age)
        if t != -x or t % 13:
            raise AssertionError("missed command boundary")
        result.append(Visit(t, command, i+1, w[0]))
        if w[0] == "1":
            return result
    for _, w in states:
        if "1" in w:
            raise AssertionError("unexpected late one")
    return result


def replay(bit, edit=None, backend="auto"):
    """Directly replay every tick for one letter, including its full delay."""
    if bit not in ("0", "1"):
        raise ValueError("expected one bit")
    cells = patch(bit)
    t = -next(iter(cells))
    start = 28-41*(13*(t//STRIDE+1)+5)
    x = Row("".join(str(cells.get(i, field(i-20))) for i in range(start, 43)), start, WALL)
    if edit is not None and not 0 <= edit < t:
        raise ValueError("the sample engine edits after observing its tick")
    flip = None if edit is None else (edit, edit-t)
    name, values = sample(x, ((u, 0, 6) for u in range(t+1)), backend, flip=flip)
    first = next((u for u, w in enumerate(values) if w == DETECTOR), None)
    if first != (t if int(bit) ^ (edit is not None) else None):
        raise AssertionError("wrong ordinary decision")
    return name, first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="0010")
    parser.add_argument("--ordinary", action="store_true")
    args = parser.parse_args()
    for visit in verify(args.word):
        print(visit)
    if args.ordinary:
        for bit in "01":
            print(bit, replay(bit), "edit", replay(bit, 5000))
