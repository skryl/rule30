"""First-clearance observer for a cyclic tag queue on one Rule 30 orbit.

The observer follows a moving frame, restarts at its own events, and compares
a variable-width band with an earlier observation. It is not a fixed detector.
"""

import argparse
from dataclasses import dataclass

from research.compass.tally.compass_tally import Board, evolve, period
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row, binary


def body(word):
    """Read 0,b,1 blocks with the first bit at the lowest address."""
    value = 0
    for bit in reversed(binary(word)):
        value = 8*value+4+2*int(bit)
    return value


def launch(j, word):
    if j < 0:
        raise ValueError("negative address")
    return (body(word)+1) << j


def header(program):
    counts = [body(rule)//2 for rule in program.rules]
    width = max(1, max(counts).bit_length())
    return "".join(f"{n:0{width}b}"[::-1] for n in counts)


def encode(program, word, backend="auto"):
    """Compile the full input patch. Both periodic tails are zero."""
    q = Board(0, header(program))
    stamp = q.P*launch(0, word)+1
    _, (bits,) = sample(Row(q.header), [(stamp, -stamp, 2*stamp+len(q.header))], backend)
    return Row(bits, -2*stamp)


@dataclass(frozen=True)
class Pop:
    start: int
    address: int
    first: int
    bit: str | None
    end: int


@dataclass(frozen=True)
class Event:
    head: Pop
    phase: int
    count: int
    search: tuple[Pop, ...]
    marks: tuple[int, ...]
    saved: str
    end: int

    @property
    def halted(self):
        return self.head.bit is None


class Observer:
    """Read an installed row with only the table dimensions supplied.

    Every sample uses a right-moving site. In these coordinates the exact
    equation on any suffix is x_j ^= (x_{j+1} | x_{j+2}). The cache can
    therefore widen by restarting the same unedited trajectory.
    """

    def __init__(self, row, size, length):
        if min(size, length) < 1 or length % size or row.right != "0":
            raise ValueError("need a rectangular program and blank right tail")
        self.row = row
        self.size = size
        self.length = length
        self.tick = 0
        self.samples = {}
        self.width = 0
        self._cover(64)

    def _cover(self, width):
        if width > self.width:
            self.width = max(width, 2*self.width)
            stop = max(self.length+2, self.row.start+len(self.row.data))
            self.cache = {0: int(cone(self.row, -self.width, stop)[::-1], 2)}
            self.current = 0

    def window(self, t, start, stop):
        self._cover(-start)
        if t not in self.cache:
            k = self.current if self.current <= t else 0
            self.cache[t] = evolve(self.cache[k], t-k)
            self.current = max(t, self.current)
        length = stop-start
        word = (self.cache[t] >> (self.width+start)) & ((1 << length)-1)
        bits = f"{word:0{length}b}"[::-1]
        self.samples[t, t+start, length] = bits
        return bits

    def board(self):
        payload = self.window(self.tick+2*period(self.length)-1, 1, self.length+1)
        return Board(0, payload)

    def band(self, q, t, j):
        return self.window(t, 1-q.distance(j), -1)

    def wait(self, q, t, j, target=None):
        """Take the first positive strobe with the requested physical band."""
        if target is None:
            target = "0"*(q.distance(j)-3)+"1"
        while True:
            t += q.P
            if self.band(q, t, j) == target:
                return t

    def ray(self, q, t, j):
        r = -q.distance(j)
        return self.window(t, r, r+1)

    def pop(self, q, t):
        j = 0
        while self.ray(q, t, j) == "0":
            j += 1
        if self.band(q, t, j) != "0"*(q.distance(j)-3)+"1":
            raise AssertionError("no valid head contact")
        a = self.wait(q, t, j)
        if self.ray(q, a, j+1) == "0":
            return Pop(t, j, a, "1", a)
        z = self.wait(q, a, j+1)
        bit = None if self.ray(q, z, j+2) == "1" else "0"
        return Pop(t, j, a, bit, z)

    def marked(self, instruction):
        """Report a marked one before looking up any appendant."""
        if not 0 <= instruction < self.size:
            raise ValueError("marker outside the program")
        head = self.pop(self.board(), self.tick)
        if head.bit == "1" and head.address//3 % self.size == instruction:
            return head.first
        return None

    def observe(self):
        """Find one event without a rank, source rule, tape or duration."""
        q = self.board()
        head = self.pop(q, self.tick)
        phase = head.address//3 % self.size
        width = self.length//self.size
        bank = q.data[width*phase:width*(phase+1)]
        count = int(bank[::-1], 2) if head.bit == "1" else 0
        t = head.end
        saved = ""
        search, marks = [], []
        if count:
            while True:
                p = self.pop(q, t)
                search.append(p)
                t = p.end
                if p.bit is None:
                    break
            k = p.address
            for _ in range(count-2):
                t = self.wait(q, t, k+1)
                marks.append(t)
            saved = self.band(q, head.end, k)
            t = self.wait(q, t, k, saved)
        self.tick = t
        return Event(head, phase, count, tuple(search), tuple(marks), saved, t)

    def verify(self, backend="auto"):
        """Compare every raw measurement with a separate full Rule 30 run."""
        windows = sorted(self.samples)
        used, actual = sample(self.row, windows, backend)
        for key, value in zip(windows, actual):
            if self.samples[key] != value:
                raise AssertionError(("orbit mismatch", key, value))
        return used


def check(program, word, events):
    """Independent comparison with the source and the proved time formulas."""
    q = Board(0, header(program))
    base = launch(0, word)
    states = list(program.states(word, len(events)))
    for i, event in enumerate(events):
        phase, tape = states[i]
        j = 3*i
        expected = tape[:1] or None
        start = q.P*(launch(j, tape)-base)
        if (event.head.start, event.head.address, event.head.bit, event.phase) != (
                start, j, expected, phase):
            raise AssertionError(("head", i, tape, event))
        production = program.rules[phase] if expected == "1" else ""
        if event.count != body(production)//2:
            raise AssertionError(("program", event.count, production))
        if event.halted:
            end = (q.P << (j+2))-q.P*base
        else:
            end = q.P*(launch(j+3, states[i+1][1])-base)
        if event.end != end:
            raise AssertionError(("return", i, end, event))
        if production:
            k = j+3*len(tape)
            if (tuple(r.bit for r in event.search) != (*tape[1:], None)
                    or event.search[-1].address != k
                    or len(event.marks) != event.count-2
                    or event.end-event.head.end != (q.P*body(production) << k)):
                raise AssertionError(("append", i, production, event))
        elif event.search or event.marks or event.end != event.head.end:
            raise AssertionError(("extra work", i, event))


def replay(program, word, steps=4, backend="auto"):
    if steps < 1:
        raise ValueError("need a positive event bound")
    row = encode(program, word, backend)
    obs = Observer(row, len(program.rules), len(header(program)))
    events = []
    for _ in range(steps):
        event = obs.observe()
        events.append(event)
        if event.halted:
            break
    check(program, word, events)
    return obs.verify(backend), events


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,0", help="comma-separated binary appendants")
    parser.add_argument("--word", default="1")
    parser.add_argument("--steps", type=int, default=4, help="maximum events, including report")
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "avx512", "avx2", "scalar", "python"))
    args = parser.parse_args()
    program = Program(tuple(args.rules.split(",")))
    used, events = replay(program, args.word, args.steps, args.backend)
    print("backend", used, "program bits", header(program))
    for event in events:
        print(event)
