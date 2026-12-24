"""One timed bit stream and one activation marker. No freshness channel.

The downstream chain receives only a bit or absence on each tick.
The head answer first becomes available to the command receiver on
the tag's return, before the corresponding append starts.
"""
from research.compass_queue.overview.compass_queue import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.queue_dial.kite.queue_dial_kite import Relay, Visit
from research.queue_dial.orbit.queue_dial_orbit import seed


class Scout:
    def __init__(self, pole):
        self.x = self.pole = pole
        self.phase = 0
        self.chase = None
        self.opened = False
        self.bits = [0, 0]
        self.marker = 0

    def advance(self, tick, raw, relay):
        self.bits = [b >> 1 for b in self.bits]
        self.marker >>= 1
        if not self.opened:
            if self.chase is not None:
                self.chase -= 1
            elif raw:
                self.chase = 0
            if self.chase == self.x:
                self.opened = True
                self.marker = 1 << -self.x
        if self.phase == 0:
            color = relay.packet(self.pole+tick-self.x)
            if color is not None:
                self.bits[int(color == 0)] |= 1 << -self.x
        self.x -= self.phase % 2 == 0
        self.phase = (self.phase+1) % 4
        bit = next((b for b, lane in enumerate(self.bits) if lane & 1), None)
        return bit, bool(self.marker & 1)


def gate(phase, bits):
    if phase == 1:
        second = bits[1] is not None and bits[2] is None
        return second or any(bits[i] == 1 for i in (0, 2, 4, 6))
    target = int(phase == 2)
    return bits[0] == target or bits[2] == target


class Cell:
    def __init__(self, phase):
        self.phase = phase
        self.previous = [None]*12
        self.temporary = None

    def flags(self):
        virgin = self.previous[0] is None
        held = not virgin and not gate(self.phase, self.previous)
        return virgin, held, self.previous[1] is None

    def observe(self, bit):
        z = [bit, *self.previous]
        forward = gate(self.phase, z)
        hit = forward and not gate((self.phase+1) % 3, z[::2])
        self.previous = z[:12]
        return forward, hit


class Chain:
    def __init__(self):
        self.cells = []
        self.pending = {}
        self.events = {}

    def at(self, pos):
        if pos == len(self.cells):
            self.cells.append(Cell(pos % 3))
        return self.cells[pos]

    def advance(self, bit):
        here, self.pending, self.events = self.pending, {}, {}
        if bit is not None:
            here[0] = bit
        for pos, b in here.items():
            cell = self.at(pos)
            virgin, held, early = cell.flags()
            forward, hit = cell.observe(b)
            self.events[pos] = virgin, held, early, hit
            if forward:
                self.pending[pos+1] = b

    def outward(self, pos):
        if pos in self.events:
            return self.events[pos]
        virgin, held, early = self.at(pos).flags()
        return virgin, held, early, False


class Trip:
    def __init__(self, symbol):
        self.symbol = symbol  # None requests a pop
        self.pos = 0
        self.stage = "out"
        self.remaining = 0
        self.answer = "written"

    def inward(self):
        if self.pos:
            self.pos -= 1
            self.stage = "back"
            self.remaining = 0
        else:
            self.stage = "finish"
            self.remaining = 2

    def decide(self, cell, early):
        if self.symbol is not None:
            b = int(self.symbol)
            self.remaining = b if cell.phase == 1 else 2+2*b
        elif cell.phase == 2:
            self.answer = "1"
        elif early:
            self.answer = "halt"
        else:
            self.answer = "0"
            self.remaining = 8
        self.stage = "alert" if self.answer == "halt" else "align"

    def advance(self, chain):
        if self.stage == "out":
            virgin, held, early, hit = chain.outward(self.pos)
            cell = chain.at(self.pos)
            selected = virgin if self.symbol is not None else hit
            if not selected:
                if cell.temporary is not None:
                    raise AssertionError("phase bit already in use")
                cell.temporary = held
                self.pos += 1
                return
            self.decide(cell, early)

        if self.stage == "alert":
            chain.at(self.pos).temporary = None
            if self.pos == 0:
                return self.answer
            self.pos -= 1
            return

        if self.stage == "back" and not self.remaining:
            cell = chain.at(self.pos)
            if cell.temporary is None:
                raise AssertionError("missing phase bit")
            self.remaining = 1+cell.temporary
            cell.temporary = None
        if self.pos not in chain.events:
            return
        if self.stage == "align":
            self.stage = "turn"
        else:
            self.remaining -= 1
        if self.remaining == 0:
            if self.stage == "finish":
                return self.answer
            self.inward()


class Controller:
    def __init__(self, program):
        self.rules = program.rules
        self.phase = 0
        self.ready = False
        self.remaining = 2
        self.trip = None
        self.word = iter(())

    def advance(self, chain, marker):
        if marker:
            self.ready = True
            return
        if not self.ready:
            return
        answer = None
        if self.trip:
            status = self.trip.advance(chain)
            if status is None:
                return
            if status == "halt":
                return status
            if status != "written":
                answer = status
                self.word = iter(self.rules[self.phase] if answer == "1" else "")
                self.phase = (self.phase+1) % len(self.rules)
        elif self.remaining:
            if 0 not in chain.events:
                return
            self.remaining -= 1
            if self.remaining:
                return

        self.trip = Trip(next(self.word, None))
        now = self.trip.advance(chain)
        if now is not None:
            if now != "halt" or answer is not None:
                raise AssertionError("unexpected instantaneous completion")
            return now
        return answer


def observe(row, program, horizon, stride=1):
    if row.data != "1" or row.start > 0 or row.start % 2:
        raise ValueError("expected one high at a nonpositive even site")
    if horizon < 0 or stride < 1:
        raise ValueError("expected a nonnegative horizon and positive stride")
    bits = 1
    relay, scout = Relay(), Scout(row.start)
    controller, chain = Controller(program), Chain()
    visits, rows = [], {}
    for tick in range(horizon+1):
        if tick:
            bits ^= (bits << 1) | (bits << 2)
        if tick % stride == 0:
            rows[tick] = bits
        relay.advance(bits)
        raw = row.start+tick >= 0 and bits >> (row.start+tick) & 1
        bit, marker = scout.advance(tick, raw, relay)
        chain.advance(bit)
        answer = controller.advance(chain, marker)
        if answer is not None:
            visits.append(Visit(tick, answer))
            if answer == "halt":
                if any(c.temporary is not None for c in chain.cells):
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
    expected = []
    for n, (_, v) in enumerate(program.states(w, len(visits))):
        age = 8**n*(body(v)+2)
        delay = 6*8**n*(10-2*int(v[0])) if v else 6*n
        tick = body(w)+6*age+delay
        if tick > horizon:
            break
        expected.append(Visit(tick, v[:1] or "halt"))
    if visits != expected:
        raise AssertionError((visits, expected))
    return mode, visits, len(rows), used


if __name__ == "__main__":
    for rules, w, horizon, stride in [(("",), "", 12, 1), (("0",), "1", 800, 1),
                                     (("01", "", ""), "1", 6200, 61),
                                     (("10", "", ""), "1", 6200, 61)]:
        print(rules, w, replay(Program(rules), w, horizon, stride=stride))
