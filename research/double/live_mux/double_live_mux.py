"""One physical multiplexer cell per simultaneous-test instruction bit."""

import argparse
from typing import NamedTuple

from research.double.live_grid import double_live_grid as grid
from research.double.live_mirror import double_live_mirror as mirror
from research.double.live_triple import double_live_triple as triple
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class Cell(NamedTuple):
    x: bool
    y: bool
    yes: bool
    no: bool

    def out(self):
        return self.yes if self.x and self.y else self.no


class Circuit(NamedTuple):
    """Each wire is a constant or a literal of one threshold bit."""
    x: str
    y: str
    yes: str
    no: str

    def read(self, x, y):
        values = {"0": False, "1": True, "x": x, "y": y, "X": not x, "Y": not y}
        return Cell(*(values[c] for c in self))


def synth(a, b, c, d):
    """Choose the wiring for one truth table in order 00,10,01,11."""
    if a == b == c:
        return Circuit("x", "y", d, a)
    if a == b == d:
        return Circuit("X", "y", c, a)
    if a == c == d:
        return Circuit("x", "Y", b, a)
    if b == c == d:
        return Circuit("X", "Y", a, b)
    if a == c and b == d:
        return Circuit("x", "1", b, a)
    if a == b and c == d:
        return Circuit("1", "y", c, a)
    return Circuit("x", "1", "y" if d == "1" else "Y", "y" if c == "1" else "Y")


def circuits(tables):
    """Program-only compilation. No actual input or path is used."""
    words = triple._program_words(tables)
    return [tuple(synth(*w[j:j+4]) for j in range(4, len(w), 4)) for w in words]


def length(count):
    return 1+grid.span(count)


def fixed(value):
    return Cell(True, False, False, value)


def layout(tables, horizon, state):
    q, x, y = state
    program = circuits(tables)
    count = len(program)
    side, layer, _ = grid.geometry(count, horizon)
    if min(x, y) < 0 or not 0 <= q < count:
        raise ValueError("invalid initial state")
    centre = count*(side*horizon+horizon)+q
    cells = []
    for i in range(side):
        for j in range(side):
            for code in program:
                fields = [gate.read(x+i > horizon, y+j > horizon) for gate in code]
                cells.append([fixed(True), *fields]*2)
    offsets = (side*count, count, -side*count, 0, -count, 0)
    out = []
    for t in range(horizon+1):
        for double in reversed(cells) if t % 2 else cells:
            out.extend(double)
        marks = [4*layer-1+(a if t % 2 else -a) for a in offsets]
        for j in range(2*layer, 6*layer):
            flags = [False, bool(t % 2), t == horizon]
            flags.extend(j == w for w in marks)
            flags.extend([j == marks[3]]*(length(count)-9))
            out.extend(map(fixed, flags))
    return out[2*centre*length(count):]


def seed(cells, *, prefix=False):
    """Backsolve the site-0 column. The full row has alternating/blank tails."""
    size = 2+(96 if prefix else 384)*len(cells)
    timeline = (1 << size)-1
    for n, (x, y, yes, no) in enumerate(cells):
        for phase, low in ((81, y), (85, not x), (89, yes), (91, no)):
            if low:
                timeline ^= 1 << (96*n+phase)
    u, v = timeline, timeline ^ (timeline >> 1)
    west = []
    for _ in range(size):
        west.append("1" if u & 1 else "0")
        u, v = v, (v >> 1) ^ (u | v)
    return Row("".join(reversed(west)), 1-size, left="10")


def install(tables, horizon, state):
    return seed(layout(tables, horizon, state))


def route(count, samples):
    """Read the status and each branch word directly, with no output merge."""
    def blocks():
        it = iter(samples)
        while True:
            b = []
            for _ in range(length(count)):
                try:
                    b.append(next(it))
                except StopIteration:
                    return
            yield mirror.read(count, b[:1]+b[3:9], b[1:3], b[1:])
    visits = mirror.route(count, blocks())
    return [(tick//(64*grid.span(count))*96*length(count), event)
            for tick, event in visits]


def observe(count, row, limit, backend="auto", *, flip=None):
    windows = ((96*j+95, 3, 1) for j in range(limit))
    _, raw = sample(row, windows, backend, flip=flip)
    try:
        return route(count, (s == "1" for s in raw))
    except StopIteration:
        raise ValueError("incomplete trace") from None


def replay(tables, horizon, initial, *, backend="auto"):
    count = len(tables[0])
    cells = layout(tables, horizon, initial)
    row = seed(cells, prefix=True)
    visits = observe(count, row, len(cells), backend)
    if len(visits) != horizon+1:
        raise AssertionError("incorrect terminal marker")
    state = initial
    for tick, event in visits:
        q, x, y = state
        table = tables[int(x > 0)+2*int(y > 0)]
        halt = table[q].kind == "halt"
        if event[:4] != (q, x > 0, y > 0, halt):
            raise AssertionError(("state", tick, state, event))
        state = state.step(table)
        if not halt and event.edge()[1] != state.pc:
            raise AssertionError(("edge", tick, state, event))
    return visits


def switch(pin=None, backend="auto"):
    """Physical switch prefix and arithmetic clock over the verified suffix."""
    tables = tuple((grid.Instruction("decX", 2) if d == 3 else grid.Instruction("incX"),
                    grid.Instruction("halt"), grid.Instruction("decY", 1, 1))
                   for d in range(4))
    cells = layout(tables, 2, grid.State(0, 1, 1))
    if cells[12] != Cell(True, True, True, False):
        raise AssertionError("incorrect gate")
    trace = [v.out() for v in cells]
    row = seed(cells[:13], prefix=True)
    phases = {"y": 82, "x": 86, "yes": 90, "no": 92}
    change = (96*12+phases[pin], 1) if pin is not None else None
    _, raw = sample(row, [(96*i+95, 3, 1) for i in range(13)], backend, flip=change)
    data = [s == "1" for s in raw]
    if data[:12] != trace[:12] or data[12] != (pin in (None, "no")):
        raise AssertionError("unexpected intervention")
    trace[:13] = data
    return route(3, trace)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--steps", type=int, default=1)
    args = parser.parse_args()
    for tick, packet in replay(triple.example(), args.steps, grid.State(0, args.x, args.y)):
        print(tick, packet)
