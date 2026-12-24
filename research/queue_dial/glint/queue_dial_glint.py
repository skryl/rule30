"""Forward-only Rule 30 with a sparse bank of external moving probes.

The observer sees a single current row through the callable at(depth).
Depth zero follows the right edge. Neither the word nor elapsed time
is supplied to the controller. The observer has random spatial access.
"""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.queue_dial.anchor.queue_dial_anchor import locate, seed
from research.queue_dial.kite.queue_dial_kite import Visit


@dataclass
class Work:
    opening: int = 0
    bank: int = 0
    extension: int = 0
    snapshot: int = 0
    comparison: int = 0


class Bank:
    def __init__(self, row):
        home, right = locate(row)
        self.original = (0, 1, right-home)
        self.marks = []
        self.work = Work()

    def scan(self, at):
        for i, z in enumerate(self.marks):
            self.work.bank += 1
            if at(z) != (z in self.original):
                return i, z, False
        z = self.marks[-1]+1 if self.marks else 0
        while True:
            self.work.extension += 1
            if at(z) != (z in self.original):
                return len(self.marks), z, True
            z += 1

    def freeze(self, at, selected, full):
        # Up through the first differing ray all answers are implied.
        # An empty queue or single high may require no extra samples.
        result = []
        for z in self.marks:
            if not full and z == selected:
                break
            if z <= selected:
                b = (z in self.original) ^ (z == selected)
            else:
                self.work.snapshot += 1
                b = at(z)
            result.append((z, b))
        return result

    def matches(self, at, saved):
        for z, value in saved:
            self.work.comparison += 1
            if at(z) != value:
                return False
        return True


class Reader:
    def __init__(self, row, program):
        self.bank = Bank(row)
        self.home, self.edge = locate(row)
        self.sensor, self.crossed = self.edge-2, False
        self.rules, self.phase, self.pending = program.rules, 0, ""
        self.mode = "loading"
        self.count, self.saved = 0, []
        self.probe(self.edge, lambda z: z in self.bank.original)

    def probe(self, edge, at):
        if not self.crossed:
            self.bank.work.opening += 1
            self.crossed = bool(at(edge-self.sensor))
        if self.crossed and self.sensor == self.home-2:
            self.mode = "command"
        self.sensor -= 1

    def advance(self, at):
        """Use exactly one new row and return the answer at a command."""
        self.edge += 1
        if self.mode == "loading":
            self.probe(self.edge, at)
        bank = self.bank
        rank, selected, fresh = bank.scan(at)
        answer = "1" if rank % 3 == 0 else "halt" if fresh else "0"
        output = None
        if self.mode == "waiting" and bank.matches(at, self.saved):
            self.count -= 1
            if not self.count:
                self.mode = "append" if self.pending else "command"
        if self.mode == "append":
            b, self.pending = self.pending[0], self.pending[1:]
            self.count = (2+int(b)) * (1 if answer == "halt" else 2)
            self.saved = bank.freeze(at, selected, True)
            self.mode = "waiting"
        elif self.mode == "command":
            output = answer
            if answer == "halt":
                self.mode = "halted"
            else:
                self.count = 1 if answer == "1" else 5
                self.saved = bank.freeze(at, selected, False)
                self.pending = self.rules[self.phase] if answer == "1" else ""
                self.phase = (self.phase+1) % len(self.rules)
                self.mode = "waiting"
        if fresh:
            bank.marks.append(selected)
        return output


def observe(row, program, horizon, stride=1):
    if horizon < 0 or stride < 1:
        raise ValueError("expected a nonnegative horizon and positive stride")
    reader = Reader(row, program)
    visits, bits = [], int(row.data, 2)
    rows = {0: bits}
    for tick in range(1, horizon+1):
        bits ^= (bits << 1) | (bits << 2)
        answer = reader.advance(lambda z: (bits >> z) & 1)
        if tick % stride == 0 or tick == horizon or answer is not None:
            rows[tick] = bits
        if answer is not None:
            visits.append(Visit(tick, answer))
            if answer == "halt":
                break
    return visits, reader.bank, rows


def replay(program, w, horizon, offset=0, backend="auto", stride=1):
    row = seed(w, offset)
    visits, bank, rows = observe(row, program, horizon, stride)
    windows = [(t, row.start-t, len(row.data)+2*t) for t in rows]
    mode, raw = sample(row, windows, backend)
    if [int(v, 2) for v in raw] != list(rows.values()):
        raise AssertionError("native and packed fields disagree")
    expected = []
    for n, (_, v) in enumerate(program.states(w, len(visits))):
        tick = 8**n*(body(v)+2)
        if tick > horizon:
            break
        expected.append(Visit(tick, v[:1] or "halt"))
    if visits != expected:
        raise AssertionError((visits, expected))
    return mode, visits, bank.marks, bank.work, len(rows)


if __name__ == "__main__":
    for rules, w, horizon in [(("",), "", 2), (("0",), "1", 128),
                              (("01", "", ""), "1", 1024),
                              (("10", "", ""), "1", 1024),
                              (("1",), "1", 4096)]:
        print(rules, w, replay(Program(rules), w, horizon, offset=-37))
