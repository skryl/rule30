"""Forward replay of an external signal scheduler for the Tint relay.

The gate has no access to age, the body of the logical queue, future
packets, or either width. Coordinates below simulate travelling markers.
Only contact and return to the endpoint trigger decisions.
"""
from dataclasses import dataclass

from research.general.rule30.rule30 import Program
from research.queue_dial.tint.queue_dial_tint import Visit, replay as tint_replay


@dataclass
class Echo:
    """One outbound marker with a periodic gait and a full speed chase."""
    gait: str = "100"
    phase: int = 0
    marker: int = 0
    chase: int | None = None
    returning: bool = False

    def fire(self):
        """A simultaneous launch and chase returns immediately."""
        if self.chase is not None:
            raise AssertionError("repeated chase")
        self.chase = 0
        return self.marker == 0

    def advance(self):
        if self.returning:
            self.chase -= 1
            return self.chase == 0
        self.marker += self.gait[self.phase] == "1"
        self.phase = (self.phase+1) % len(self.gait)
        if self.chase is not None:
            self.chase += 1
            self.returning = self.chase == self.marker
        return False


class Writer:
    """A one-pass appendant consumer. Empty means no surviving tail."""

    def __init__(self, word):
        self.bits = iter(word)

    def start(self, empty, record):
        """Return true exactly on completion of the entire appendant."""
        bit = next(self.bits, None)
        if bit is None:
            return True
        self.high = bit == "1"
        self.empty = empty
        self.records = 0
        self.final = False
        self.echo = None if empty and self.high else Echo()
        # The first record for a surviving tail may occur right now.
        # For an empty tail the start itself was the setup record.
        return self.accept() if record and not empty else False

    def accept(self):
        self.records += 1
        if self.empty and self.high:
            if self.records == 2:
                return self.start(False, True)
        elif self.empty or self.records == 3:
            self.final = True
            if self.echo.fire():
                raise AssertionError("early final return")
        elif self.records == (1 if self.high else 2):
            if self.echo.fire():
                self.echo = Echo()
        return False

    def advance(self, record):
        if self.echo and self.echo.advance():
            if self.final:
                return self.start(False, record)
            self.echo = Echo()
        return self.accept() if record else False


class Gate:
    """Start at ordinary tick one. Later calls advance one ordinary tick."""

    def __init__(self, program, w):
        self.rules = program.rules
        self.phase = 0
        self.input = w
        self.pending = Echo("10000")
        self.active = self.tuning = self.writer = None
        self.count = 0
        self.halted = False

    def begin(self, word, empty, record):
        self.writer = Writer(word)
        return self.writer.start(empty, record)

    def advance(self, packet):
        if self.halted:
            return None
        record = packet is not None and packet[1]
        if self.pending:
            self.pending.advance()
        if self.tuning:
            self.tuning.advance()
        done = self.writer is not None and self.writer.advance(record)
        pulse = record if self.active is None else self.active.advance()
        if not pulse:
            if done:
                raise AssertionError("writer finished between front pulses")
            return None

        if self.active is None:
            done = self.begin(self.input, True, record)
            self.input = None
        elif self.count:
            self.count -= 1
            if self.count == 0:
                if self.pending is not None:
                    raise AssertionError("stray marker at pop")
                self.pending, self.tuning = self.tuning, None
                done = self.begin(self.appendant, self.empty, record)

        self.active, self.pending = self.pending, None
        if self.active.fire():
            raise AssertionError("front reflection has no delay")
        if done:
            self.writer = None
            if packet == (0, True):
                self.halted = True
                return packet
            if packet not in ((0, False), (2, False), (2, True)):
                raise AssertionError("invalid entry packet")
            high = packet[0] == 2
            self.empty = packet[1]
            self.count = 8 if high else 10
            self.tuning = Echo("100" if high else "1001000")
            self.appendant = self.rules[self.phase] if high else ""
            self.phase = (self.phase+1) % len(self.rules)
        if self.count != 1:
            self.pending = Echo()
        return packet if done else None


def forward(program, w, feed):
    """One pass on the packet iterator. The transcript is write-only."""
    gate = Gate(program, w)
    for age, packet in enumerate(feed):
        if not age:
            if packet is not None:
                raise AssertionError("expected a blank initial packet")
            continue
        if gate.advance(None) is not None:
            raise AssertionError("event on wrong tick parity")
        report = gate.advance(packet)
        if report is not None:
            yield Visit(age, report)
        if gate.halted:
            return


def replay(program, w, horizon, backend="auto", stride=1):
    """Compare with physical Tint simulation and its direct CTS check."""
    mode, feed, expected, rows = tint_replay(program, w, horizon, backend, stride)
    visits = list(forward(program, w, iter(feed)))
    if visits != expected:
        raise AssertionError((visits, expected))
    return mode, visits, rows


if __name__ == "__main__":
    for rules, w, horizon in [(("",), "", 64), (("0",), "1", 2048),
                              (("1",), "0", 256), (("1",), "1", 2048)]:
        mode, visits, rows = replay(Program(rules), w, horizon)
        print(mode, rules, w, [v.tick for v in visits], rows, "physical rows")
