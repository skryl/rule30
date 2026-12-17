"""Timed Queue and Ring observers with serial tap reads on unedited orbits."""

import argparse
from dataclasses import dataclass

from research.compass_queue.overview import compass_queue as queue
from research.compass.ring import compass_ring as ring
from research.compass.tally.compass_tally import Board, evolve, period
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Window:
    exponent: int
    first: int
    second: int | None
    accepted: bool


@dataclass(frozen=True)
class Event:
    start: int
    address: int
    head: str | None
    pop: int
    windows: tuple[Window, ...]
    end: int


class Scope:
    """Only observations at nondecreasing times are allowed.

    The evolving integer is the exact moving suffix of the simulated
    Rule 30 row. The samples dictionary belongs to the independent check.
    """

    def __init__(self, row, is_ring, width):
        self.row, self.hex, self.width = row, is_ring, width
        self.time = self.start = 0
        self.samples = {}
        stop = 150 if self.hex else max(2, row.start+len(row.data))
        self.bits = int(cone(row, -width, stop)[::-1], 2)

    def read(self, tick, r, n=1):
        if tick < self.time:
            raise AssertionError("lookback")
        if r < -self.width or (self.hex and r+n > 150):
            raise ValueError("replay strip too narrow")
        dt = tick-self.time
        if dt:
            self.bits = ring.move(self.bits, self.width, dt) if self.hex else evolve(self.bits, dt)
        self.time = tick
        value = (self.bits >> (self.width+r)) & ((1 << n)-1)
        self.samples[tick, r, n] = f"{value:0{n}b}"[::-1]
        return value

    def verify(self, backend):
        if self.hex:
            return ring.verify(self.row, self.samples, self.width, backend)
        keys = sorted(self.samples)
        used, actual = sample(self.row, [(t, t+r, n) for t, r, n in keys], backend)
        for key, value in zip(keys, actual, strict=True):
            if self.samples[key] != value:
                raise AssertionError(("orbit mismatch", key, value))
        return used

    def scan(self, size=0, length=0):
        """Follow the left-moving pair. Read the fixed header when present."""
        roll = 2*period(length)-1
        t = 0
        while True:
            if length and t == roll:
                payload = self.read(self.start+t, 1, length)
            pair = self.read(self.start+t, -3-2*t, 2)
            if pair != 2:
                hit = 2*t+int(bool(pair & 2))
                break
            t += 1
        if self.hex:
            self.P, self.distance = ring.P, ring.distance
        else:
            if t < roll:
                payload = self.read(self.start+roll, 1, length)
            q = Board(0, f"{payload:0{length}b}"[::-1])
            self.P, self.distance = q.P, q.distance
            self.width_bits = length//size
            self.header = payload
        i = 0
        while self.distance(i) < hit+2:
            i += 1
        if self.distance(i) != hit+2 or self.time >= self.start+(self.P << i):
            raise AssertionError("address calibration or arrival failed")
        return i

    def probe(self, origin, i, a):
        """Keep the first viable strobe until a zero or a complete run.

        A zero excludes every other start through that tick. Once a full
        run is found there can be no other one in the same window.
        """
        s = 1 << i
        left = (a-1)*s
        right = a*s if self.hex else a*s-s//2
        r = -self.distance(i+1)
        span = (-r-3)//2
        if not 0 <= span < self.P*2*s:
            raise AssertionError("bad span")
        d = left
        while d < right:
            start = origin+d*self.P
            for tick in range(start, start+span+1):
                if not self.read(tick, r):
                    d = (tick-origin)//self.P+1
                    break
            else:
                side = start+2*s*self.P
                accepted = self.read(side, 2 if self.hex else -self.distance(i+2))
                return Window(i, start, side, bool(accepted))
        return Window(i, origin+left*self.P, None, False)

    def append(self, origin, count):
        if not count:
            return (), origin
        if self.hex:
            step, a, divisor = 4, 38+52*((count-320)//416), 8
        else:
            step, a, divisor = 3, 2+8*((count-4)//8), 1
        windows = []
        i = 0
        while True:
            if not divisor*(a+2) <= count < divisor*(1 << step)*(a-1):
                raise AssertionError("overlapping trials")
            event = self.probe(origin, i, a)
            windows.append(event)
            if event.accepted:
                if (count << i) % divisor:
                    raise AssertionError("fractional strobe")
                return tuple(windows), origin+self.P*((count << i)//divisor)
            i += step

    def binary(self, size, length):
        i = self.scan(size, length)
        s = self.P << i
        if self.read(self.start+s, -self.distance(i+1)):
            stop = self.start+3*s
            bit = None if self.read(stop, -self.distance(i+2)) else "0"
        else:
            stop, bit = self.start+s, "1"
        phase = i//3 % size
        m = (self.header >> (self.width_bits*phase)) & ((1 << self.width_bits)-1)
        windows, end = self.append(stop, 2*m if bit == "1" else 0)
        return Event(self.start, i, bit, stop, windows, end)

    def hexadecimal(self, table):
        start = self.start
        if self.read(start, 2):
            return Event(start, 0, None, start, (), start)
        head = self.read(start, 142)
        selected = [entry for r, entry in zip(ring.LINES, table, strict=True)
                    if self.read(start, r)]
        if len(selected) != head:
            raise AssertionError("inconsistent program lines")
        i = self.scan()
        s = self.P << i
        stop = start+s*(1 if head else 3)
        if self.read(stop, -self.distance(i+1)):
            stop += 2*s
            if self.read(stop, -self.distance(i+2)):
                stop += 4*s
        count = 0
        if selected and selected[0]:
            fresh, saved = selected[0]
            count = 8*fresh if self.read(stop, 2) else saved
        windows, end = self.append(stop, count)
        return Event(start, i//4, str(head), stop, windows, end)


def replay(layout, program, word, steps=1, backend="auto", width=128):
    """Only this independent checker uses the source word after encoding."""
    if steps < 1 or width < 1 or layout not in ("ring", "queue"):
        raise ValueError("use a positive event bound, width and a valid layout")
    is_ring = layout == "ring"
    if is_ring:
        if len(program.rules) != 3:
            raise ValueError("Ring needs three entries")
        table = [(ring.body(v)-12, (ring.body("0"+v)-202)//2) if v else None
                 for v in program.rules]
        row = ring.encode(word, backend)
        launch, stride, p = ring.launch, 1, ring.P
    else:
        length = len(queue.header(program))
        row = queue.encode(program, word, backend)
        launch, stride, p = queue.launch, 3, period(length) << 4
    scope = Scope(row, is_ring, width)
    events = []
    for _ in range(steps):
        event = scope.hexadecimal(table) if is_ring else scope.binary(len(program.rules), length)
        events.append(event)
        scope.start = event.end
        if event.head is None:
            break
    for k, (phase, tape) in enumerate(program.states(word, len(events)-1)):
        e = events[k]
        j = k*stride
        base = launch(0, word)
        if (e.start, e.head) != (p*(launch(j, tape)-base), tape[:1] or None):
            raise AssertionError(("head", k, e))
        if not tape:
            stop = e.start if is_ring else p*((4 << j)-base)
            if e.end != stop:
                raise AssertionError(("empty", k, e))
            continue
        entry = program.rules[phase] if tape[0] == "1" else ""
        pop = p*(launch(j+stride, tape[1:])-base)
        end = p*(launch(j+stride, tape[1:]+entry)-base)
        if (e.address, e.pop, e.end) != (j, pop, end):
            raise AssertionError(("transition", k, e))
        if entry:
            rank = (4 if is_ring else 3)*(k+len(tape))
            if e.windows[-1].exponent != rank or not e.windows[-1].accepted:
                raise AssertionError(("rank", k, e))
    return scope.verify(backend), events


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("layout", choices=("ring", "queue"))
    parser.add_argument("--rules", help="comma-separated binary appendants")
    parser.add_argument("--word", default="10")
    parser.add_argument("--steps", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    rules = args.rules or ("0,," if args.layout == "ring" else "0,")
    used, events = replay(args.layout, Program(tuple(rules.split(","))), args.word,
                          args.steps, args.backend)
    print("backend", used)
    for e in events:
        print(e)
