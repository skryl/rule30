"""An external controller using local color history at adjacent sites.

Each site has four previous colors and one temporary bit. Queries
move one site per ordinary tick and pause only for incoming pulses.
The physical Rule 30 field is read-only.
"""
from research.compass_queue.overview.compass_queue import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.queue_dial.kite.queue_dial_kite import Visit
from research.queue_dial.orbit.queue_dial_orbit import Scout, Stream, seed
from research.queue_dial.ripple.queue_dial_ripple import ColorLane, Station


class Cell(Station):
    temporary = None

    def flags(self):
        """Empty history and whether the last arrival was held here."""
        a, _, c, _ = self.previous
        return a is None, a == self.phase and c != (self.phase+1) % 3


class Chain:
    def __init__(self):
        self.cells = []
        self.pending = {}
        self.events = {}

    def at(self, pos):
        if pos == len(self.cells):
            self.cells.append(Cell(pos % 3))
        return self.cells[pos]

    def advance(self, color):
        self.events = {}
        here, self.pending = self.pending, {}
        if color is not None:
            here[0] = color
        for pos, shade in here.items():
            cell = self.at(pos)
            untouched, held = cell.flags()
            forward, mark = cell.observe(shade)
            self.events[pos] = untouched, held, mark
            if forward:
                self.pending[pos+1] = shade

    def outward(self, pos):
        # Read history immediately before a possible simultaneous pulse.
        if pos in self.events:
            return self.events[pos]
        unused, held = self.at(pos).flags()
        return unused, held, False


class Trip:
    """One outward tag, one inward tag and bounded local waiting."""

    def __init__(self, writing, extra):
        self.writing = writing
        self.remaining = extra
        self.pos = 0
        self.stage = "out"

    def inward(self):
        if self.pos:
            self.pos -= 1
            self.stage = "back"
            self.remaining = 0
        else:
            self.stage = "finish"
            self.remaining = 2

    def advance(self, chain):
        if self.stage == "out":
            unused, held, match = chain.outward(self.pos)
            stop = unused if self.writing else match
            if stop:
                self.stage = "align"
            else:
                cell = chain.at(self.pos)
                if cell.temporary is not None:
                    raise AssertionError("phase bit already in use")
                cell.temporary = held
                self.pos += 1
                return False
        if self.stage == "back" and not self.remaining:
            cell = chain.at(self.pos)
            if cell.temporary is None:
                raise AssertionError("missing phase bit")
            self.remaining = 1+cell.temporary
            cell.temporary = None
        if self.pos not in chain.events:
            return False
        if self.stage == "align":
            self.stage = "turn"
        else:
            self.remaining -= 1
        if self.remaining == 0:
            if self.stage == "finish":
                return True
            self.inward()
        return False


class Controller:
    def __init__(self, program):
        self.rules = program.rules
        self.phase = 0
        self.remaining = 2
        self.trip = None
        self.word = iter(())

    def advance(self, packet, chain):
        if self.trip:
            if not self.trip.advance(chain):
                return
            if packet is None:
                raise AssertionError("trip ended without a packet")
            self.trip = None
        if packet is None:
            return
        if self.remaining:
            self.remaining -= 1
            return
        bit = next(self.word, None)
        if bit is not None:
            b = int(bit)
            extra = b if packet == (False, True) else 2+2*b
            self.trip = Trip(True, extra)
            self.trip.advance(chain)
            return
        high, fresh = packet
        if not high and fresh:
            return "halt"
        self.word = iter(self.rules[self.phase] if high else "")
        self.phase = (self.phase+1) % len(self.rules)
        self.trip = Trip(False, 0 if high else 8)
        self.trip.advance(chain)
        return "1" if high else "0"


def observe(row, program, horizon, stride=1):
    if row.data != "1" or row.start > 0 or row.start % 2:
        raise ValueError("expected one high at a nonpositive even site")
    if horizon < 0 or stride < 1:
        raise ValueError("expected a nonnegative horizon and positive stride")
    bits = 1
    stream, scout = Stream(), Scout(row.start)
    lane, chain = ColorLane(), Chain()
    controller = Controller(program)
    visits, rows = [], {}
    for tick in range(horizon+1):
        if tick:
            bits ^= (bits << 1) | (bits << 2)
        if tick % stride == 0:
            rows[tick] = bits
        stream.advance(bits)
        chain.advance(lane.advance(scout, stream, tick))
        raw = row.start+tick >= 0 and bits >> (row.start+tick) & 1
        packet = scout.advance(raw, stream, tick)
        answer = controller.advance(packet, chain)
        if answer is not None:
            visits.append(Visit(tick, answer))
            if answer == "halt":
                if any(cell.temporary is not None for cell in chain.cells):
                    raise AssertionError("uncleared phase bit")
                break
    rows[tick] = bits
    windows = [(t, row.start-t, 2*t+1) for t in rows]
    return visits, windows, list(rows.values()), len(chain.cells)


def replay(program, w, horizon, backend="auto", stride=1):
    row = seed(w)
    visits, windows, rows, used = observe(row, program, horizon, stride)
    mode, raw = sample(row, windows, backend)
    if [int(v, 2) for v in raw] != rows:
        raise AssertionError("native and packed fields disagree")
    d = body(w)
    expected = []
    for n, (_, x) in enumerate(program.states(w, len(visits))):
        tick = d+6*8**n*(body(x)+2)
        if tick > horizon:
            break
        expected.append(Visit(tick, x[:1] or "halt"))
    if visits != expected:
        raise AssertionError((visits, expected))
    if used and 6*(1 << (used-1)) >= 2*(windows[-1][0]-d):
        raise AssertionError("station outside the logarithmic bound")
    return mode, visits, len(rows), used


if __name__ == "__main__":
    for rules, w, horizon, stride in [(("",), "", 12, 1), (("0",), "1", 800, 1),
                                     (("01", "", ""), "1", 6200, 61),
                                     (("10", "", ""), "1", 6200, 61)]:
        print(rules, w, replay(Program(rules), w, horizon, stride=stride))
