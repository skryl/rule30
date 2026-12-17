"""Repeated in-place X/Y transfers and a fixed Thue–Morse alarm in Rule 30."""
import argparse
from typing import NamedTuple

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.double_relay.guard.double_relay_guard import _digit, _evolve, _number, _step, word
from research.double_relay.watch.double_relay_watch import Digit, State, _natural
from research.double_relay.wire.double_relay_wire import Geometry, Machine, _inspect
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row


# The two destinations of a decrement are the positive and zero exits.
TABLE = {
    "first": ("decY", "second", "keep3"),
    "second": ("decY", "third", "add2"),
    "third": ("decY", "fourth", "add1"),
    "fourth": ("decY", "save", "keep"),
    "save": ("incX", "first"),
    "keep3": ("decY", "keep2", "keep2"),
    "keep2": ("decY", "keep1", "keep1"),
    "keep1": ("decY", "keep", "keep"),
    "keep": ("decY", "scan", "scan"),
    "add2": ("decY", "add1", "add1"),
    "add1": ("decY", "add", "add"),
    "add": ("incY", "scan"),
    "scan": ("decX", "plus", "judge"),
    "plus": ("incY", "twice"),
    "twice": ("incY", "test"),
    "test": ("decX", "restore", "again"),
    "restore": ("incX", "scan"),
    "again": ("decX", "first", "first"),
    "judge": ("decY", "halt", "spin"),
    "halt": ("halt",),
    "spin": ("decY", "spin", "spin"),
}


def step(state):
    pc, x, y = state
    opcode, *dest = TABLE[pc]
    if opcode == "incX":
        return State(dest[0], x+1, y)
    if opcode == "incY":
        return State(dest[0], x, y+1)
    if opcode == "decX":
        return State(dest[x == 0], max(0, x-1), y)
    if opcode == "decY":
        return State(dest[y == 0], x, max(0, y-1))
    return state


def dispatch(state):
    op = TABLE[state.pc][0]
    zero = (state.x == 0 if op == "decX" else state.y == 0 if op == "decY" else None)
    return state.pc, zero, step(state).pc


def tape(x, y):
    """Compute only the upper sizes. Neither the low bit nor the live path is used."""
    x, upper = _natural(x), _natural(y)//2
    commands = []
    while True:
        n, b = divmod(upper, 2)
        commands.extend([0]*5*n+[0, 0, 0, 2*b, 0])
        amount = x+n
        if not amount:
            return commands+[0, 0]
        commands.extend([0, 0, 0, 2, 2]*amount)
        x, upper = 0, amount


def install(x, y, *, backend="python"):
    ds = tape(x, y)
    g = Geometry(len(ds))
    address = g.pin-17
    data = "".join(bit(37+i-address) for i in range(9+g.horizon, address))
    data += f"{9937:017b}"[::-1]
    for d in reversed(ds):
        data = _digit(d, data, backend)
    data += str(y % 2)+"1"
    if len(data) != g.site-7:
        raise AssertionError("bad patch length")
    return Machine(g, Row(data, 9, LEFT))


def answer(x, y):
    return ((_natural(x)+_natural(y)//4).bit_count()+(y % 4).bit_count()) % 2


def _during(state, phase):
    for _ in range(phase):
        state = step(state)
    return state


def _marks(ds):
    """Recover the two amounts from the physical suffix padded to a multiple of five plus two."""
    n = r = size = b = 0
    for j in range(len(ds)-3, 3, -5):
        if ds[j] == 2:
            if n:
                size = 2*(n-1)+b
            n, r, b = 0, r+1, 0
        else:
            if not n:
                size, b = r, int(ds[j-1] == 2)
            n, r = n+1, 0
    return n, r, size, b


def _decode(ds, q, i):
    if not ds:
        return State("halt" if q else "spin", 0, 0)
    n, r, size, b = _marks([0]*i+ds)
    if n:
        state = State("first", size-(n-1), 4*(n-1)+2*b+q)
    else:
        state = State("scan", r, 2*(size-r)+(q ^ int(i == 4)))
    return _during(state, i)


def _position(g, raw, lo):
    distance = g.site+1+g.horizon-(lo+raw.bit_length()-1)
    if distance < 0:
        return None
    n, rem = divmod(distance, 13)
    if rem or n > g.capacity:
        raise ValueError("read off the instruction clock")
    return n, (2-n) % 5, g.pin+9*n


def read(g, raw, lo):
    """Read a current live row without past states, elapsed time or initial values."""
    p = _position(g, raw, lo)
    if p is None:
        return State("spin", 0, 0)
    n, i, s = p
    ds = _inspect(_number(raw, s-lo-22*n, 22*n+2), n)
    return _decode(ds, _number(raw, s-lo), i)


def controller(window, phase, count):
    """Read the label, DEC zero flag and next label from 235 bits plus clock."""
    if not 0 <= phase < 5 or not 0 < count <= 10:
        raise ValueError("invalid phase or remaining count")

    def tap(j):
        if j < phase:
            return 0
        k = j-phase
        if k >= count:
            return None
        # At 13*k the moving head has shifted by -9*k.
        return _evolve(window >> (216-18-22*k), 13*k) & 1

    a, b, c = tap(3), tap(4), tap(9)
    q = _number(window, 216)
    if b is None:
        state = State("scan", 0, q)
    elif b:
        state = State("scan", 1 if c == 0 else 2, q ^ int(phase == 4))
    else:
        state = State("first", 0, (4 if c == 0 else 2*a)+q)
    return dispatch(_during(state, phase))


class Point(NamedTuple):
    tick: int
    site: int
    state: State
    zero: bool | None


class Trace(NamedTuple):
    points: tuple
    writes: tuple
    edits: tuple
    date: int
    column: str
    spatial: int | None

    @property
    def temporal(self):
        t = self.column.find("00")
        return t if t >= 0 else None

    @property
    def missing(self):
        return next((t for t in range(11, len(self.column))
                     if self.column[t-11] != self.column[t]), None)


def replay(machine, *, edits=(), extra=12):
    """Observe all instructions. Reverse any specified remainder writes in situ."""
    g, row = machine
    edits = tuple(_natural(i) for i in edits)
    if len(set(edits)) != len(edits):
        raise ValueError("choose distinct writes")
    end = g.date+1+_natural(extra)
    lo = 1-end
    raw = int(cone(row, lo, g.site+2)[::-1], 2)
    points, writes, changes, column = [], [], [], []
    spatial = sent = None
    for t in range(end+1):
        def cell(j, width=1):
            return _number(raw, j-lo-t, width)

        if t <= g.horizon and t % 13 == 0:
            n, phase, s = _position(g, raw, lo+t)
            state = read(g, raw, lo+t)
            q = cell(s)
            if sent is not None:
                assert sent == q
            if n:
                local = controller(cell(s-216, 235), phase, min(n, 10))
                assert local == dispatch(state)
                points.append(Point(t, s, state, local[1]))
                d = 2*cell(s-18)+cell(s-13)
                assert cell(s-22, 22) == word(d) and cell(s+1)
            else:
                assert cell(s-17, 17) == 9937 and cell(s+1)
                points.append(Point(t, s, state, dispatch(state)[1]))
        if t < g.horizon and t % 13 == 11:
            sign = cell(s-7)
            closing = cell(s-2)
            assert 2*sign+closing == (d-q) % 4
            writing = state.pc in ("add", "keep")
            if writing and len(writes) in edits:
                changes.append((t, s-7))
                raw ^= 1 << (s-7-lo-t)
            sent = cell(s-7)
            if writing:
                writes.append(Digit(t, s-7, q, d, closing, sign, sent))
        column.append(str(cell(2)))
        if spatial is None and cell(1, 3) == 0:
            spatial = t
        raw = _step(raw)
    if len(changes) != len(edits):
        raise ValueError("edit beyond the final write")
    result = Trace(tuple(points), tuple(writes), tuple(changes), g.date, "".join(column), spatial)
    assert result.temporal == spatial == (g.date if sent else None)
    assert result.missing == (g.date+1 if sent else None)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--edit", type=int, action="append", default=[])
    args = parser.parse_args()
    machine = install(args.x, args.y)
    trace = replay(machine, edits=args.edit)
    print("patch length", len(machine.row.data), "capacity", machine.geometry.capacity)
    for d in trace.writes:
        receiver = trace.points[d.tick//13+1]
        print("sign", d.tick, d.site, d.sign, "reload", receiver.state)
    print("exit", trace.points[-1].state, "first 00", trace.temporal,
          "first 000", trace.spatial, "missing high", trace.missing)
