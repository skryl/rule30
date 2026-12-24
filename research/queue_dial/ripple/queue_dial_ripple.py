"""Read the untouched Orbit field with no retained timing reflectors.

Every message and signal advances on ordinary ticks. A passive chain
stores four previous colors at each reached site. For a pop, the first
matching site sends two replies. The temporary echo lane cancels their
common travel time, then is available for the append.
"""
from research.compass_queue.overview.compass_queue import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.queue_dial.kite.queue_dial_kite import Relay, Visit
from research.queue_dial.orbit.queue_dial_orbit import Burst, Echo, Scout, Stream, seed


class ColorLane:
    """Use the same scout and send its color even before activation."""

    def __init__(self):
        self.east = [0]*3

    def advance(self, scout, relay, tick):
        self.east = [x >> 1 for x in self.east]
        if scout.phase == 0:
            shade = Relay.packet(relay, scout.pole+tick-scout.x)
            if shade is not None:
                self.east[shade] |= 1 << -scout.x
        for i, word in enumerate(self.east):
            if word & 1:
                return i


class Station:
    def __init__(self, phase):
        self.phase = phase
        self.previous = [None]*4

    def observe(self, color):
        saved = self.previous
        self.previous = [color, *saved[:3]]
        a = self.phase
        b, c = (a+1) % 3, (a+2) % 3
        forward = color != a or saved[1] == b
        selected = color == b and saved[3] != c
        return forward, selected


class Chain:
    """Only a neighbor receives a forwarded color, one tick later."""

    def __init__(self):
        self.stations = []
        self.pending = {}

    def advance(self, color):
        here, self.pending = self.pending, {}
        if color is not None:
            here[0] = color
        marks = {}
        for pos, shade in here.items():
            if pos == len(self.stations):
                self.stations.append(Station(pos % 3))
            carry, marks[pos] = self.stations[pos].observe(shade)
            if carry:
                self.pending[pos+1] = shade
        return marks


class Pop:
    """Cursor and reply denote positions. The receiver gets pulses only."""

    def __init__(self, high, marks):
        self.cursor = 0
        self.waiting = False
        self.count = 1 if high else 5
        self.reply = None
        self.echo = Echo()
        self.second = False
        self.read(marks)

    def read(self, marks):
        if not self.waiting:
            if marks.get(self.cursor):
                self.waiting = True
                self.reply = self.cursor
            else:
                self.cursor += 1
        elif self.count and self.cursor in marks:
            self.count -= 1
            if self.count == 0:
                self.reply = self.cursor
        if self.reply == 0:
            self.echo.chase()
            self.reply = None
        if self.echo.returning == 0:
            if self.second:
                return True
            self.second = True
            self.echo = Echo()
        return False

    def advance(self, marks):
        self.echo.advance()
        if self.reply is not None:
            self.reply -= 1
        return self.read(marks)


class Controller:
    def __init__(self, program):
        self.rules = program.rules
        self.phase = 0
        self.remaining = 2
        self.pop = self.burst = None
        self.word = iter(())

    def advance(self, packet, marks):
        if self.pop:
            if not self.pop.advance(marks):
                return
            if packet is None:
                raise AssertionError("echo returned off the command grid")
            self.pop = None
        elif self.burst:
            self.burst.ordinary()
            if packet is None or not self.burst.receive(packet):
                return
            self.burst = None

        if packet is None:
            return
        if self.remaining:
            self.remaining -= 1
            return
        bit = next(self.word, None)
        if bit is not None:
            self.burst = Burst(bit, packet)
            return
        high, fresh = packet
        if not high and fresh:
            return "halt"
        self.word = iter(self.rules[self.phase] if high else "")
        self.phase = (self.phase+1) % len(self.rules)
        self.pop = Pop(high, marks)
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
        color = lane.advance(scout, stream, tick)
        marks = chain.advance(color)
        raw = row.start+tick >= 0 and bits >> (row.start+tick) & 1
        packet = scout.advance(raw, stream, tick)
        answer = controller.advance(packet, marks)
        if answer is not None:
            visits.append(Visit(tick, answer))
            if answer == "halt":
                break
    rows[tick] = bits
    windows = [(t, row.start-t, 2*t+1) for t in rows]
    return visits, windows, list(rows.values()), len(chain.stations)


def replay(program, w, horizon, backend="auto", stride=1):
    """Independent checks after running the external observation network."""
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
    if used and 6*(1 << (used-1))+used-1+d > windows[-1][0]:
        raise AssertionError("station reached too early")
    return mode, visits, len(rows), used


if __name__ == "__main__":
    for rules, w, horizon, stride in [(("",), "", 12, 1), (("0",), "1", 800, 1),
                                     (("01", "", ""), "1", 6200, 61),
                                     (("10", "", ""), "1", 6200, 61)]:
        print(rules, w, replay(Program(rules), w, horizon, stride=stride))
