"""Read and reverse individual live Y writes on a two-counter Rule 30 tape."""
import argparse
from dataclasses import dataclass
from typing import NamedTuple

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.double_relay.guard.double_relay_guard import _digit, _evolve, _number, _step, word
from research.double_relay.watch.double_relay_watch import Digit, State, _natural, count
from research.double_relay.watch_column.double_relay_watch_column import index
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Geometry:
    capacity: int

    def __post_init__(self):
        if _natural(self.capacity) < 4:
            raise ValueError("capacity must fit a terminal record and a Y digit")

    @property
    def horizon(self):
        return 13*self.capacity

    @property
    def pin(self):
        return 29+13*index(self.horizon)

    @property
    def site(self):
        return self.pin+9*self.capacity

    @property
    def date(self):
        return self.horizon+53+26*index(self.horizon)


class Machine(NamedTuple):
    geometry: Geometry
    row: Row


def room(x, y):
    return count(y)+3*_natural(x)+3


def install(x, y, capacity=None, *, backend="python"):
    """Use the two input counts, one repeated record and one fixed receiver."""
    size = room(x, y)
    g = Geometry(size if capacity is None else capacity)
    padding = g.capacity-size
    if padding < 0:
        raise ValueError("input exceeds capacity")
    tape = [2]*count(y) + [0, 0, 2]*x + [0, 2, 2] + [0]*padding
    address = g.pin-17
    data = "".join(bit(37+i-address) for i in range(9+g.horizon, address))
    data += f"{9937:017b}"[::-1]
    for d in reversed(tape):
        data = _digit(d, data, backend)
    data += str(y % 2)+"1"
    if len(data) != g.site-7:
        raise AssertionError("bad patch length")
    return Machine(g, Row(data, 9, LEFT))


def _live(a, q, n):
    if n == 0:
        return State("test" if q else "second", a, 0)
    return State("first" if n % 2 else "second", a, n-1+(q ^ (1-n % 2)))


def _written(a, q):
    if not q:
        return State("bypass", a, 0)
    return State("bump", a-1, 0) if a else State("halt", 0, 0)


def _inspect(raw, k):
    """Recover k staggered opening digits from the current physical row."""
    values = []
    for i in range(k-1, -1, -1):
        d = 2*_number(raw, 22*i+4)+_number(raw, 22*i+9)
        if _number(raw, 22*i, 22) != word(d) or not _number(raw, 22*i+23):
            raise AssertionError("bad digit or missing guard")
        values.append(d)
        raw = _evolve(raw, 13)
    return values


class Point(NamedTuple):
    tick: int
    site: int
    state: State
    zero: bool | None


def read(g, raw, lo):
    """Locate the moving head from the rightmost one, then decode the suffix."""
    distance = g.site+1+g.horizon-(lo+raw.bit_length()-1)
    if distance <= 0:
        return State("spin", 0, 0)
    k, rem = divmod(distance, 13)
    if rem or k > g.capacity:
        raise ValueError("read off the instruction clock")
    head = g.pin+9*k-lo
    q = _number(raw, head)
    tape = _inspect(_number(raw, head-22*k, 22*k+2), k)
    u = tape.count(2)
    n = next((i for i, d in enumerate(tape) if d != 2), k)
    if n == u:
        return _written(0, q)
    a = u-n-2
    if tape[:3] == [0, 2, 0]:
        return _written(a, q)
    return _live(a, q, n)


def _zero(state, raw, head):
    """Local probes for Y, early X and late X at their exact label phases."""
    high = _number(raw, head-18)
    later = _number(_evolve(raw, 13), head-40)
    if state.pc in ("first", "second"):
        zero = not high or not (_number(raw, head) or later)
        assert zero == (state.y == 0)
        return zero
    if state.pc in ("test", "bypass"):
        zero = bool(later if state.pc == "test" else high)
        assert zero == (state.x == 0)
        return zero
    return None


class Trace(NamedTuple):
    points: tuple
    digits: tuple
    writes: tuple
    edits: tuple
    terminal: int
    date: int
    column: str
    spatial: int | None

    @property
    def temporal(self):
        i = self.column.find("00")
        return i if i >= 0 else None

    @property
    def missing(self):
        return next((t for t in range(11, len(self.column))
                     if self.column[t-11] != self.column[t]), None)


def replay(machine, *, edits=(), extra=20):
    """Advance the actual row and optionally reverse specified positive X writes.

    The counter values are recovered from the row. At an edit the old and
    new signs are kept, with every column sample before and after the edit.
    """
    g, row = machine
    edits = tuple(_natural(i) for i in edits)
    if len(set(edits)) != len(edits):
        raise ValueError("choose distinct write indices")
    end = g.date+1+_natural(extra)
    lo = 1-end
    raw = int(cone(row, lo, g.site+2)[::-1], 2)
    initial = read(g, raw, lo)
    if any(i >= initial.x for i in edits):
        raise ValueError("edit beyond the last positive record")
    points, digits, writes, changes, column = [], [], [], [], []
    spatial = None
    done = False
    for t in range(end+1):
        def cell(j, width=1):
            return _number(raw, j-lo-t, width)

        if t < g.horizon:
            i, phase = divmod(t, 13)
            s = g.site-9*i
            if phase == 0:
                enabled = cell(s)
                opening = 2*cell(s-18)+cell(s-13)
                assert cell(s-22, 22) == word(opening) and cell(s+1)
                if digits:
                    assert enabled == digits[-1].sent
                writing = False
                if not done:
                    state = read(g, raw, lo+t)
                    points.append(Point(t, s, state, _zero(state, raw, s-lo-t)))
                    writing = state.pc == "bump" or (state.pc == "bypass" and state.x > 0)
                    done = state.pc == "halt" or (state.pc == "bypass" and not state.x)
            if phase == 11:
                sign = cell(s-7)
                closing = cell(s-2)
                assert 2*sign+closing == (opening-enabled) % 4
                if writing and len(writes) in edits:
                    changes.append((t, s-7))
                    raw ^= 1 << (s-7-lo-t)
                d = Digit(t, s-7, enabled, opening, closing, sign, cell(s-7))
                digits.append(d)
                if writing:
                    writes.append(d)
        if t == g.horizon:
            terminal = cell(g.pin)
            assert terminal == digits[-1].sent and cell(g.pin-17, 17) == 9937
            if points[-1].state.pc == "bypass":
                points.append(Point(t, g.pin, read(g, raw, lo+t), None))
        column.append(str(cell(2)))
        if spatial is None and cell(1, 3) == 0:
            spatial = t
        raw = _step(raw)
    assert len(writes) == initial.x and len(edits) == len(changes)
    result = Trace(tuple(points), tuple(digits), tuple(writes), tuple(changes),
                   terminal, g.date, "".join(column), spatial)
    assert result.temporal == spatial == (g.date if terminal else None)
    assert result.missing == (g.date+1 if terminal else None)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--capacity", type=int)
    parser.add_argument("--edit", type=int, action="append", default=[])
    args = parser.parse_args()
    machine = install(args.x, args.y, args.capacity)
    trace = replay(machine, edits=args.edit)
    print("patch length", len(machine.row.data), "station", machine.geometry.site)
    for d in trace.writes:
        print("sign", d.tick, d.site, d.sign, "next Y", d.sent)
    print("exit", trace.points[-1].state, "first 00", trace.temporal,
          "first 000", trace.spatial, "missing high", trace.missing)
