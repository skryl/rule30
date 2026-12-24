"""One high cell at an input-dependent position, with an external reader.

The simulation advances on ordinary ticks. The receiver gets two bits
at a time. Its persistent wall is only for the front. While writing,
the temporary pulse lane runs at physical speed and is erased on return.
"""
from research.compass_queue.overview.compass_queue import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row
from research.queue_dial.beacon.queue_dial_beacon import Marker
from research.queue_dial.kite.queue_dial_kite import Relay, Sweep, Visit


def seed(w):
    return Row("1", -body(w))


class Stream(Relay):
    """Attach a fresh bit to the first mark on each moving ray."""

    fresh = 0

    def advance(self, bits):
        old = self.past
        super().advance(bits)
        born = self.past & ~old
        self.fresh = (self.fresh << 2) | ((born | (born >> 1)) & self.mask)

    def packet(self, index):
        return super().packet(index) == 0, bool((self.fresh >> index) & 1)


class Scout:
    """Follow a 1/2-speed westward signal until a chase from zero arrives."""

    def __init__(self, pole):
        self.pole = self.x = pole
        self.phase = 0
        self.chaser = None
        self.active = False
        self.east = [0]*4

    def advance(self, raw, relay, tick):
        self.east = [p >> 1 for p in self.east]
        if not self.active:
            if self.chaser is not None:
                self.chaser -= 1
            elif raw:
                self.chaser = 0
            self.active = self.x == self.chaser
        if self.active and self.phase == 0:
            high, record = relay.packet(self.pole+tick-self.x)
            self.east[2*high+record] |= 1 << -self.x
        self.x -= self.phase % 2 == 0
        self.phase = (self.phase+1) % 4
        arrived = [k for k, p in enumerate(self.east) if p & 1]
        if len(arrived) > 1:
            raise AssertionError("return collision")
        if arrived:
            return bool(arrived[0] & 2), bool(arrived[0] & 1)


class Echo:
    """Marker at speed 1/3, chaser at speed one, full-speed return."""

    def __init__(self):
        self.mark = Marker("100")
        self.returning = None

    def chase(self):
        self.mark.launch()
        if self.mark.placed:
            self.returning = 0  # immediate contact on a current record

    def advance(self):
        if self.returning is not None:
            if self.returning:
                self.returning -= 1
            return
        self.mark.advance()
        if self.mark.placed:
            self.returning = self.mark.position


class Burst:
    """Consume record pulses and echo arrivals for one append."""

    def __init__(self, symbol, entry):
        self.one = symbol == "1"
        self.empty = entry == (False, True)
        self.count = 0
        self.second = False
        self.echo = None if self.empty and self.one else Echo()
        if not self.empty:
            self.receive(entry)  # include the present record

    def ordinary(self):
        if self.echo:
            self.echo.advance()

    def receive(self, packet):
        if packet[1]:
            self.count += 1
            if self.empty and self.one:
                return self.count == 2
            first = 1 if self.one or self.empty else 2
            if self.count == first:
                self.echo.chase()
            elif self.count == 3:
                if not self.second:
                    raise AssertionError("first echo not yet back")
                self.echo.chase()
        if self.echo and self.echo.returning == 0:
            if self.empty or self.second:
                return True
            self.second = True
            self.echo = Echo()
        return False


class Controller:
    def __init__(self, program):
        self.rules = program.rules
        self.phase = 0
        self.front = Marker("0", position=1, chase=0)
        self.remaining = 2
        self.sweep = self.burst = None
        self.word = iter(())

    def ordinary(self):
        if self.burst:
            self.burst.ordinary()

    def receive(self, packet):
        if self.remaining:
            if self.remaining == 1:
                self.front.advance()
            self.remaining -= 1
            return
        self.front.advance()
        if self.sweep:
            if not self.sweep.advance(self.front):
                return
            self.front = self.sweep.builder
            self.sweep = None
        elif self.burst:
            if not self.burst.receive(packet):
                return
            self.burst = None
        bit = next(self.word, None)
        if bit is not None:
            self.burst = Burst(bit, packet)
            return
        high, fresh = packet
        if not high and fresh:
            return "halt"
        self.word = iter(self.rules[self.phase] if high else "")
        self.phase = (self.phase+1) % len(self.rules)
        self.sweep = Sweep(4, "10") if high else Sweep(5, "101010100")
        return "1" if high else "0"


def observe(row, program, horizon, stride=1):
    """Read through the first alarm or a finite replay bound."""
    if row.data != "1" or row.start > 0 or row.start % 2:
        raise ValueError("expected one high at a nonpositive even site")
    if horizon < 0 or stride < 1:
        raise ValueError("expected a nonnegative horizon and positive stride")
    bits = 1
    stream, scout = Stream(), Scout(row.start)
    controller = Controller(program)
    first = None
    visits, rows = [], {}
    for tick in range(horizon+1):
        if tick:
            bits ^= (bits << 1) | (bits << 2)
            controller.ordinary()
        if tick % stride == 0:
            rows[tick] = bits
        stream.advance(bits)
        raw = row.start+tick >= 0 and bits >> (row.start+tick) & 1
        packet = scout.advance(raw, stream, tick)
        if packet is not None:
            if first is None:
                first = tick
            answer = controller.receive(packet)
            if answer is not None:
                visits.append(Visit(tick, answer))
                if answer == "halt":
                    break
    rows[tick] = bits
    windows = [(t, row.start-t, 2*t+1) for t in rows]
    return first, visits, windows, list(rows.values())


def replay(program, w, horizon, backend="auto", stride=1):
    """After observation compare independent native rows and logical states."""
    row = seed(w)
    first, visits, windows, rows = observe(row, program, horizon, stride)
    mode, raw = sample(row, windows, backend)
    if [int(v, 2) for v in raw] != rows:
        raise AssertionError("native and packed fields disagree")
    d = body(w)
    if first != (7*d if 7*d <= horizon else None):
        raise AssertionError("startup signal disagrees")
    expected = []
    for n, (_, x) in enumerate(program.states(w, len(visits))):
        tick = d+6*8**n*(body(x)+2)
        if tick > horizon:
            break
        expected.append(Visit(tick, x[:1] or "halt"))
    if visits != expected:
        raise AssertionError((visits, expected))
    return mode, first, visits, len(rows)


if __name__ == "__main__":
    for rules, w, horizon, stride in [(("",), "", 12, 1), (("0",), "1", 800, 1),
                                     (("01", "", ""), "1", 6200, 61),
                                     (("10", "", ""), "1", 6200, 61)]:
        print(rules, w, replay(Program(rules), w, horizon, stride=stride))
