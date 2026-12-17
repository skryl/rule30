"""Two alternating DECJZ Y instructions, then one guarded binary X decrement."""
import argparse
from dataclasses import dataclass
from typing import NamedTuple

from research.compass.four_signed.compass_four_signed import inverse
from research.double_relay.guard.double_relay_guard import FINAL, RECEIVER, _binary, _evolve, _number, _step, word
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import fast
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS

TAIL = RECEIVER + FINAL


def _natural(value):
    if type(value) is not int or value < 0:
        raise ValueError("expected a natural number")
    return value


def count(y):
    return 2*(_natural(y)//2)+1


def period(width):
    k = 11*_natural(width)+1
    return 1 << (k+k.bit_length())


def encode(x, y):
    return "1"*_natural(y)+"0"+f"{_natural(x):b}"[::-1]


def parse(data):
    if not isinstance(data, str) or set(data) - {"0", "1"}:
        raise ValueError("expected a binary word")
    ys, _, xs = data.partition("0")
    return int(xs[::-1] or "0", 2), len(ys)


@dataclass(frozen=True)
class Layout:
    width: int
    capacity: int
    beat: int = 1

    def __post_init__(self):
        if not _natural(self.width) or not _natural(self.capacity) or not _natural(self.beat):
            raise ValueError("use positive dimensions and beat")

    @property
    def blocks(self):
        return self.beat*((self.capacity+12)//13)

    @property
    def span(self):
        return self.blocks+self.width+len(TAIL)

    @property
    def pad(self):
        """Uniform all-time bound from Lean."""
        return 2048*self.span

    @property
    def compact(self):
        """A shorter clock multiple for the finite Python replay."""
        return 8*((7*len(TAIL)+4*self.width+2*self.beat*self.capacity+47)//48)

    def install(self, x, y, *, uniform=False, backend="auto"):
        """Parity-coded countdown with selectable beat."""
        return self._load(x, y, False, uniform, backend)

    def clock(self, x, y, *, uniform=False, backend="auto"):
        """Unit-rate machine with a literal two-phase PC and unary Y."""
        if self.beat != 1:
            raise ValueError("the alternating clock requires beat one")
        return self._load(x, y, True, uniform, backend)

    def _load(self, x, y, clock, uniform, backend):
        n = _natural(y)+1 if clock else count(y)
        if _natural(x).bit_length() > self.width or n > self.capacity:
            raise ValueError("input exceeds layout")
        ticks = self.beat*n
        delay = self.pad if uniform else self.compact
        size = self.span+delay
        station = 6*(len(TAIL)+delay)+9*self.width
        start = -80*size
        # The landing row, anchored at the moving enable bit, is
        # independent of Y everywhere strictly west of that bit.
        tail = fast(TAIL, delay, 1, backend)
        spare = station-ticks-start-22*self.width-len(tail)
        if spare < 0:
            raise AssertionError("insufficient western margin")
        tail = ("1" if spare % 2 else "")+"01"*(spare//2)+tail
        bank = _binary(x, self.width, tail, backend)
        if clock:
            # Both phase rows undergo the same inverse extension. The
            # caller always gets the first PC, for all values of Y.
            first, second = bank+"01", bank+"11"
            for _ in range(n):
                first, second = inverse(1, second, backend), inverse(1, first, backend)
            data = first+"0"*ticks
        else:
            target = bank+str(1-y % 2)+"1"
            data = inverse(ticks, target, backend)+"0"*ticks
        return Installation(self, Row(data, start, "10"), station, delay, clock)


class Installation(NamedTuple):
    layout: Layout
    row: Row
    station: int
    delay: int
    clock: bool


class State(NamedTuple):
    pc: str
    x: int
    y: int


class Digit(NamedTuple):
    tick: int
    site: int
    enabled: int
    opening: int
    closing: int
    sign: int
    sent: int


class Trace(NamedTuple):
    states: tuple
    digits: tuple
    terminal: int
    outcome: State | None
    packet: int
    date: int
    hits: tuple
    clear: bool


def _bits(x, width):
    return f"{x:0{width}b}"[::-1]


def read(layout, station, raw, left, clock=False):
    """Read one exact finite row, with the blank east side implicit.

    raw has bit zero at physical site left. The supplied interval
    must contain the rightmost one and all 22*width+1 rays before it.
    """
    width = layout.width
    head = raw.bit_length()-2
    span = 22*width
    distance = station-left-head
    j = head-span
    bank = _number(raw, j, span+2)
    if distance >= 0:
        n, r = divmod(distance, layout.beat)
        if r or n > layout.capacity:
            raise ValueError("not an instruction boundary")
        bank = _evolve(bank, distance % period(width))
    else:
        # Undo on this finite prefix equals rotating forward to the next
        # period. This avoids the large theoretical period for late runs.
        ticks = -distance % period(width)
        if ticks:
            bank = int(inverse(ticks, _bits(bank, span+2), "python")[::-1], 2)
    q = _number(bank, span)
    x = 0
    for i in range(width):
        j = span-22*(i+1)
        digit = _number(bank, j+9)
        if _number(bank, j, 22) != word(digit):
            raise ValueError("malformed bank")
        x |= digit << i
        bank = _evolve(bank, 13)
    if distance < 0:
        return State("halt" if q and not x else "spin", max(0, x-q), 0)
    if clock:
        if n == 0:
            return State("test" if q else "spin", x, 0)
        return State("second" if _number(raw, head) else "first", x, n-1)
    if n == 0:
        return State("test" if q else "second", x, 0)
    return State("first" if n % 2 else "second", x, n-q)


def replay(board, *, edit_y=False, edit_sign=False):
    """Replay a single orbit. The optional edits flip individual physical sites."""
    layout, row, station, delay, clock = board
    if edit_y and layout.beat != 1:
        raise ValueError("Y edit requires the one-tick layout")
    w = layout.width
    first = int(row.data[::-1], 2)
    ticks = station-row.start-(first.bit_length()-2)
    full = ticks+13*(w+len(TAIL))
    date = full+13*delay+4
    end = date+23
    lo = min(row.start, -64-end)
    raw = int(cone(row, lo, max(station+2, end+73))[::-1], 2)
    states, digits, hits = [], [], []
    clear = True
    outcome = None
    # Physical site i is bit i-lo-t on the moving frame at tick t.
    for t in range(end+1):
        def cell(i, width=1):
            return _number(raw, i-lo-t, width)

        if edit_y and t == ticks-1:
            raw ^= 1 << (station-1-lo-t)
        if t <= ticks and (ticks-t) % layout.beat == 0:
            s = read(layout, station, raw, lo+t, clock)
            if clock and t < ticks:
                assert cell(station) == (s.y == 0)
                assert cell(station-s.y-1) == (s.pc == "second")
            elif layout.beat == 1 and s.pc == "first":
                assert (cell(station) and not cell(station-1)) == (s.y == 0)
            elif s.pc == "second":
                assert cell(station+1) == (s.y == 0)
            states.append(s)
        if ticks <= t < ticks+13*w:
            i, phase = divmod(t-ticks, 13)
            a = station-9*i
            if phase == 0:
                enabled, opening = cell(a), cell(a-13)
                assert cell(a+1) and cell(a-22, 22) == word(opening)
            if phase == 11:
                sign = cell(a-7)
                closing = cell(a-2)
                assert 2*sign+closing == (opening-enabled) % 4
                if edit_sign and i == 0:
                    raw ^= 1 << (a-7-lo-t)
                digits.append(Digit(t, a-7, enabled, opening, closing, sign, cell(a-7)))
        if t == ticks+13*w:
            terminal = cell(station-9*w)
            assert cell(station-9*w+1)
        if t == ticks+13*w+1 and not edit_sign:
            outcome = read(layout, station, raw, lo+t, clock)
        if t == ticks+13*(w+len(RECEIVER)):
            packet = PACKETS.index(cell(station-9*w-6*len(RECEIVER), 8))
            assert packet == 4*terminal
        pattern = cell(-64, 137)
        if t < full and pattern & ((1 << 64)-1) == 0xAAAAAAAAAAAAAAAA:
            clear = False
        if pattern == DETECTOR:
            hits.append(t)
        raw = _step(raw)
    for i, digit in enumerate(digits):
        assert digit.sent == (digits[i+1].enabled if i+1 < w else terminal)
    return Trace(tuple(states), tuple(digits), terminal, outcome, packet, date, tuple(hits), clear)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--edit-y", action="store_true")
    parser.add_argument("--edit-sign", action="store_true")
    args = parser.parse_args()
    board = Layout(max(1, args.x.bit_length()), args.y+1).clock(args.x, args.y)
    result = replay(board, edit_y=args.edit_y, edit_sign=args.edit_sign)
    for state in result.states:
        print(*state)
    for digit in result.digits:
        print(digit)
    print("terminal", result.terminal, "state", result.outcome)
    print("detector", result.hits, "through tick", result.date+23)
