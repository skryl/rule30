"""Random access to the fixed eight-appendant Binary interpreter.

The input is a compressed word in the literal cyclic tag alphabet. A
doubling tree stores repeated equal frames. Successive words are obtained
by track_symbolic.advance from the common binary substitution alone.
A separate reader counts the two pointers without listing every frame.
"""
from functools import cache
from typing import NamedTuple

from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout, Row, counter, index, letter
from research.double_relay_bobbin_track.symbolic import double_relay_bobbin_track_symbolic as tape
from research.double_relay.bobbin_universal.double_relay_bobbin_universal import ENTRY, PROGRAM, State, initial


class _Lookup:
    def __init__(self, length, get):
        self.length = length
        self.get = cache(get)

    def __len__(self):
        return self.length

    def __getitem__(self, i):
        if not 0 <= i < self.length:
            raise IndexError(i)
        return self.get(i)


class Binary(Layout):
    """The 312-letter layout with a lazy row table and exact capacity."""
    def __init__(self, program=PROGRAM):
        self.program = tuple(program)
        counter.validate(self.program, State(0, 0, 0))

        def row(i):
            c = letter(i)

            def out(b):
                return tuple(map(index, counter.output(self.program, b, c)))

            return Row(counter.kind(self.program, c), counter.flag(self.program, c),
                       out(False), out(True))

        self.table = _Lookup(312*len(self.program), row)
        self.symbols = range(3*len(self.table)+3)
        b = self.B = 2 << (len(self.symbols)-1).bit_length()
        self.lanes = {"even": (8*b, 4*b), "odd": (8*b, 0),
                      "before": (16*b, 8*b), "after": (16*b, 6*b),
                      "stop": (2*b, b), "rest": (2*b, b//2)}
        self.width = _Lookup(len(self.symbols), self._width)
        # A two-output entry emits a shadow and two checks. At most
        # one check has its broadcast flag set. A nonhalt admits equality.
        active = any(op != "halt" for op, *_ in self.program)
        self.N = 16*b*(50*b+3 if active else 36*b+2)
        self._payload = {}


def _repeat(b, u, n):
    powers = []
    while n:
        if n % 2:
            powers.append(u)
        n //= 2
        if n:
            u = b.join((u, u))
    return b.join(powers)


def _reverse(x, width):
    return int(f"{x:0{width}b}"[::-1], 2)


def encode(layout, state):
    """Encode a compact CM2 input with at most four exceptional cells."""
    counter.validate(layout.program, state)
    k = max(1, state.x.bit_length(), state.y.bit_length())
    x, y = _reverse(state.x, k), _reverse(state.y, k)
    mid = 1 << (k-1)
    b = tape.Builder(layout.N)

    def frame(s):
        return b.join(b.run(r) for r in (-s, 1, s-layout.width[s]))

    def cell(j):
        c = counter.Cell(state.pc, "start", j == x, j == y, j == 0, j == mid)
        return frame(4+3*index(c)+(j == 0))

    ordinary = cell(-1)
    nodes = []
    start = 0
    for j in sorted({0, mid, x, y}):
        nodes.extend((_repeat(b, ordinary, j-start), cell(j)))
        start = j+1
    nodes.extend((_repeat(b, ordinary, (1 << k)-start), frame(2)))
    return b.join(nodes)


class Snapshot(NamedTuple):
    width: int
    pc: int
    phase: str
    # Positions of first, middle, X and Y. A missing mark is -1.
    marks: tuple[int, ...]

    def state(self):
        if self.phase != "start":
            raise ValueError("not an instruction boundary")
        first, middle, x, y = self.marks
        k = self.width.bit_length()-1
        if (k < 1 or self.width != 1 << k or first != 0 or
                middle != self.width//2 or min(x, y) < 0):
            raise ValueError("incomplete counter geometry")
        return State(self.pc, _reverse(x, k), _reverse(y, k))


def _one(i):
    c = letter(i)
    marks = tuple(0 if b else -1 for b in (c.first, c.middle, c.x, c.y))
    return Snapshot(1, c.pc, c.phase, marks)


def _join(pieces):
    width = 0
    pc = phase = None
    marks = [-1]*4
    for p in pieces:
        if p is None:
            continue
        if width and (p.pc != pc or p.phase != phase):
            raise ValueError("inconsistent program counter or phase")
        pc, phase = p.pc, p.phase
        for i, offset in enumerate(p.marks):
            if offset >= 0:
                if marks[i] >= 0:
                    raise ValueError("duplicate pointer or endpoint")
                marks[i] = width+offset
        width += p.width
    return Snapshot(width, pc, phase, tuple(marks)) if width else None


def read(layout, word):
    return tape.reduce(layout, word, None, _one, _join)


def replay(layout, word, passes):
    """Run binary selections. Readouts are never fed into advance()."""
    if passes < 0:
        raise ValueError("negative budget")
    sweeps = commands = 0
    yield 0, tape.Result(word, 0, 0), read(layout, word)
    for tick in range(1, passes+1):
        word, ds, dc = tape.advance(layout, word)
        sweeps += ds
        commands += dc
        if not word.blocks:
            end, ds, dc = tape.drain(word)
            yield tick, tape.Result(end, sweeps+ds, commands+dc), None
            return
        yield tick, tape.Result(word, sweeps, commands), read(layout, word)


def specimen():
    """The fixed interpreter on one HALT, large enough to need compression."""
    layout = Binary()
    value = initial((("halt",),), State(0, 0, 0)).pack()
    return layout, encode(layout, State(ENTRY, value, 0))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--passes", default=65, type=int)
    args = parser.parse_args()
    a, root = specimen()
    print("layout", len(a.table), a.B, a.N, "appendants", a.lengths)
    print("input bits", 8*root.bits)
    for tick, result, snap in replay(a, root, args.passes):
        if snap is None or snap.phase == "start" or tick == args.passes:
            print("passes", tick, "sweeps", result.sweeps,
                  snap.state() if snap and snap.phase == "start" else snap)
            print("CTS commands", result.commands)
