"""Literal two-counter clock and the first two-zero report on Rule 30 column 2."""
import argparse
from dataclasses import dataclass
from typing import NamedTuple

from research.compass.four_signed.compass_four_signed import inverse
from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.double_relay.guard.double_relay_guard import _back, _binary, _border, _number, _step, word
from research.double_relay.watch.double_relay_watch import Digit, Layout, State, _natural, read
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row


def index(t):
    """Closest Flare key compatible with the canonical background."""
    t = _natural(t)
    return 10+8*t-11*((2*t+2)//3)


@dataclass(frozen=True)
class Geometry:
    width: int
    capacity: int

    def __post_init__(self):
        if not _natural(self.width) or not _natural(self.capacity):
            raise ValueError("use positive dimensions")

    @property
    def age(self):
        return self.capacity+13*self.width

    @property
    def key(self):
        return index(self.age)

    @property
    def pin(self):
        return 29+13*self.key

    @property
    def site(self):
        return self.pin+9*self.width

    def time(self, y):
        if _natural(y) >= self.capacity:
            raise ValueError("Y exceeds capacity")
        return y+1+13*self.width

    def date(self, y):
        return self.time(y)+53+26*self.key

    def start(self, y):
        # Align all outward left periods when the available capacity
        # exceeds the actual countdown. The canonical input starts at 9.
        return 9-39*(self.age-self.time(y)) % 143


class Machine(NamedTuple):
    geometry: Geometry
    row: Row


def _bank(x, y, width, target, backend):
    data = _binary(x, width, target, backend)
    first, second = data+"01", data+"11"
    for _ in range(y+1):
        first, second = inverse(1, second, backend), inverse(1, first, backend)
    return first


def install(x, y, geometry=None, *, dummy=False, backend="python"):
    """The canonical row, optionally computed by the independent dummy repair."""
    x, y = _natural(x), _natural(y)
    g = geometry or Geometry(max(1, x.bit_length()), y+1)
    if x.bit_length() > g.width:
        raise ValueError("X exceeds width")
    t, start = g.time(y), g.start(y)
    address = g.pin-17
    wall = "".join(bit(37+i-address) for i in range(start+t, address))
    target = wall+f"{9937:017b}"[::-1]
    if len(target) != g.pin-t-start:
        raise AssertionError("unaligned target")
    if dummy:
        # The solver consumes the two low border bits strictly before
        # arrival, without asking for the released bit.
        upper = _bank(x, y, g.width, "", backend)
        border = _border(int(upper[::-1], 2), t)
        data = _back(target, t, border, backend)+upper
    else:
        data = _bank(x, y, g.width, target, backend)
    if start+len(data)-1 != g.site-y or not data.endswith("01"):
        raise AssertionError("bad head position")
    return Machine(g, Row(data, start, LEFT))


class Trace(NamedTuple):
    states: tuple
    digits: tuple
    enable: int
    terminal: int
    outcome: State | None
    date: int
    column: str
    spatial: int | None
    edit: tuple | None

    @property
    def temporal(self):
        i = self.column.find("00")
        return i if i >= 0 else None


def replay(machine, *, edit=None, extra=24):
    """Record every site-2 sample, retaining all samples before an edit.

    edit can be "pc", "sign", or "pin". Temporal and spatial times
    denote the first tick of the matched word.
    """
    g, row = machine
    y = g.site-(row.start+len(row.data)-1)
    edits = {None: None, "pc": (y, g.site-1), "sign": (y+12, g.site-7),
             "pin": (g.time(y), g.pin)}
    if edit not in edits:
        raise ValueError("choose pc, sign or pin")
    change = edits[edit]
    date = g.date(y)
    end = date+1+_natural(extra)
    lo = 1-end
    raw = int(cone(row, lo, g.site+2)[::-1], 2)
    layout = Layout(g.width, g.capacity)
    states, digits, column = [], [], []
    spatial = outcome = None
    for t in range(end+1):
        def cell(i, width=1):
            return _number(raw, i-lo-t, width)

        if change and t == change[0]:
            raw ^= 1 << (change[1]-lo-t)
        if t <= y+1:
            s = read(layout, g.site, raw, lo+t, True)
            if t <= y:
                assert cell(g.site) == (s.y == 0)
                assert cell(g.site-s.y-1) == (s.pc == "second")
            states.append(s)
        if t == y+1:
            enable = cell(g.site)
            assert enable == (states[-2].pc == "first")
        if y+1 <= t < g.time(y):
            i, phase = divmod(t-y-1, 13)
            j = g.site-9*i
            if phase == 0:
                command = cell(j)
                opening = cell(j-13)
                assert cell(j+1) and cell(j-22, 22) == word(opening)
            if phase == 11:
                sent = cell(j-7)
                sign = sent ^ int(bool(edit == "sign" and i == 0))
                closing = cell(j-2)
                assert 2*sign+closing == (opening-command) % 4
                digits.append(Digit(t, j-7, command, opening, closing, sign, sent))
        if t == g.time(y):
            assert cell(g.pin-17, 17) == 9937 and cell(g.pin+1)
            terminal = cell(g.pin)
        if t == g.time(y)+1 and edit not in ("sign", "pin"):
            outcome = read(layout, g.site, raw, lo+t, True)
        column.append(str(cell(2)))
        if spatial is None and cell(1, 3) == 0:
            spatial = t
        raw = _step(raw)
    for i in range(1, g.width):
        assert digits[i].enabled == digits[i-1].sent
    assert terminal == (digits[-1].sent ^ int(edit == "pin"))
    result = Trace(tuple(states), tuple(digits), enable, terminal, outcome,
                   date, "".join(column), spatial, change)
    if result.temporal != spatial:
        raise AssertionError("temporal and spatial detectors disagree")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--edit", choices=("pc", "sign", "pin"))
    parser.add_argument("--dummy", action="store_true")
    args = parser.parse_args()
    machine = install(args.x, args.y, dummy=args.dummy)
    trace = replay(machine, edit=args.edit)
    print("patch length", len(machine.row.data), "station", machine.geometry.site)
    print("Y-zero", trace.states[-2], "next", trace.states[-1], "terminal", trace.terminal)
    print("first 000", trace.spatial, "first 00", trace.temporal,
          "checked through tick", len(trace.column)-1)
