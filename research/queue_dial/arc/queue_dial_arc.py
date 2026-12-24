"""One whole-row first-difference scan per tick, three depth marks and
one external walking marker. The controller never receives elapsed time.
"""
from research.compass_queue.overview.compass_queue import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.queue_dial.anchor.queue_dial_anchor import locate, seed
from research.queue_dial.kite.queue_dial_kite import Visit


class Writer:
    """Move one site per tick. A record can turn this marker around."""

    def __init__(self, empty, bit, record):
        self.counter = int(record and not empty)
        self.orders = ((1,) if bit == "0" else ()) if empty else (
            (2, 3) if bit == "0" else (1, 3)
        )
        self.x = 0
        self.returning = False
        self.arrival()

    def arrival(self):
        if not self.orders:
            return self.counter == 2
        if self.orders[0] == self.counter:
            self.returning = True
        if self.returning and self.x == 0:
            self.returning = False
            self.orders = self.orders[1:]
            return not self.orders
        return False

    def advance(self, record):
        if self.orders:
            self.x += 1 if self.returning else -1
        self.counter += int(record)
        return self.arrival()


class Reader:
    def __init__(self, row, program):
        self.home, self.edge = locate(row)
        self.sensor = self.edge-2
        self.crossed = bool(row[self.sensor])
        self.reference = 0, 1, self.edge-self.home
        self.rules, self.phase, self.pending = program.rules, 0, ""
        self.old, self.current, self.peak = 0, None, 0
        self.factor = 1
        self.state = "loading"
        self.writer = None
        self.count = 0
        self.captured = False

    def append(self, empty, record):
        b, self.pending = self.pending[0], self.pending[1:]
        self.writer = Writer(empty, b, record)
        self.state = "write"

    def advance(self, at):
        """Only query the current physical row, indexed from its east end."""
        if self.state == "loading":
            self.sensor -= 1
            self.edge += 1
            if not self.crossed:
                self.crossed = bool(at(self.edge-self.sensor))
            if self.crossed and self.sensor == self.home-2:
                self.state = "start"
        z = 0
        while bool(at(z)) == (z in self.reference):
            z += 1
        record = z >= self.peak
        if record:
            self.peak = z+1
        output = None
        if self.state == "write":
            if self.writer.advance(record):
                self.writer = None
                if self.pending:
                    self.append(False, record)
                else:
                    self.state = "start"
        elif self.state == "measure":
            if z >= self.old:
                self.count += 1
            if z >= self.current:
                high = self.count == 8*self.factor
                if not high and self.count != 2*self.factor:
                    raise AssertionError("invalid return ratio")
                self.old, self.current = self.current, None
                self.factor = 1 if high else 4
                if self.captured and not high:
                    self.state = "halted"
                    return "halt"
                output = str(int(high))
                self.pending = self.rules[self.phase] if high else ""
                self.phase = (self.phase+1) % len(self.rules)
                if self.pending:
                    self.append(self.captured, record)
                elif high:
                    self.state = "start"
                else:
                    self.count = 4
                    self.state = "delete"
        elif self.state == "delete":
            if z >= self.old:
                self.count -= 1
                if not self.count:
                    self.state = "start"
        if self.state == "start":
            self.current, self.captured = z, record
            self.count = 0
            self.state = "measure"
        return output


def observe(row, program, horizon, stride=1):
    if horizon < 0 or stride < 1:
        raise ValueError("expected a nonnegative horizon and positive stride")
    r = Reader(row, program)
    visits, bits = [], int(row.data, 2)
    rows = {0: bits}
    largest = 0
    for tick in range(1, horizon+1):
        bits ^= (bits << 1) | (bits << 2)
        answer = r.advance(lambda z: (bits >> z) & 1)
        if r.writer is not None:
            largest = max(largest, -r.writer.x)
        if tick % stride == 0 or tick == horizon or answer is not None:
            rows[tick] = bits
        if answer is not None:
            visits.append(Visit(tick, answer))
            if answer == "halt":
                break
    return visits, largest, rows


def replay(program, w, horizon, offset=0, backend="auto", stride=1):
    row = seed(w, offset)
    visits, largest, rows = observe(row, program, horizon, stride)
    windows = [(t, row.start-t, len(row.data)+2*t) for t in rows]
    mode, raw = sample(row, windows, backend)
    if [int(v, 2) for v in raw] != list(rows.values()):
        raise AssertionError("native and packed fields disagree")
    expected = []
    for n, (_, v) in enumerate(program.states(w, len(visits))):
        delay = 8 if v[:1] == "1" else 2
        tick = 8**n*(body(v)+2+delay)
        if tick > horizon:
            break
        expected.append(Visit(tick, v[:1] or "halt"))
    if visits != expected:
        raise AssertionError((visits, expected))
    return mode, visits, largest, len(rows)


if __name__ == "__main__":
    for rules, w, horizon in [(("",), "", 4), (("0",), "1", 256),
                              (("01", "", ""), "1", 2048),
                              (("10", "", ""), "1", 2048),
                              (("1",), "1", 8192)]:
        print(rules, w, replay(Program(rules), w, horizon, offset=-37))
