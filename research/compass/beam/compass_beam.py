"""A geometric append return on unmodified Rule 30. The observer places the sensors."""

import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.compass.ring import compass_ring as ring
from research.compass.shuttle import compass_shuttle as shuttle
from research.watch_head.pilot.watch_head_pilot import P


def radius(k):
    if k < 0:
        raise ValueError("need a nonnegative tap index")
    return (64*208 << (4*k))+8


def span(row, origin, tick, k, backend="auto"):
    """Two bounded searches on the same ordinary row. Sites relative to the pop."""
    b = radius(k)
    _, (data,) = sample(row, [(tick, origin-b, 2*b+144)], backend)
    left = data.find("1", 0, 2*b+1)
    right = next((i for i in range(2*b, -1, -1) if data[i] != data[i+143]), -1)
    if left < 0 or right < left+8:
        raise AssertionError("missing boundary")
    return left-b, right-b, right-left-8


def monitor(upper, tick, site):
    """First mismatch at two fixed sites. Simulate every tick from the measured suffix.

    The 144 bits at moving rays 6 to 149 give the entire upper half relevant
    here. Rays 7 and above repeat every 143 sites. The bit at ray 6 is real
    data, outside that repetition.
    """
    if len(upper) != 144 or site < tick+6:
        raise ValueError("station must be ahead of the front and upper must have 144 bits")
    x = int(upper[::-1], 2)
    mask = (1 << 144)-1
    while True:
        ray = site-tick
        if ray < 6:
            raise AssertionError("missed front")
        a = 0 if ray == 6 else 1+(ray-7) % 143
        b = 1+(ray+143-7) % 143
        if ((x >> a) ^ (x >> b)) & 1:
            return tick
        full = x | (((x >> 1) & 3) << 144)
        x = (x ^ ((full >> 1) | (full >> 2))) & mask
        tick += 1


@dataclass(frozen=True)
class Event:
    head: ring.Launch
    popped: int
    aligned: int
    address: int
    span: int
    station: int | None
    end: int


class Observer(shuttle.Observer):
    def observe(self, backend="auto"):
        head = self.launch(self.tick)
        k = head.address
        if head.bit is None:
            return Event(head, self.tick, self.tick, k, 0, None, self.tick)
        choice = self.table[head.lines.index(1)] if any(head.lines) else None
        start = tick = ring.Observer.wait(self, self.tick, k+1)
        station, width = None, 0
        if choice is not None:
            if self.window(tick, 2) == "1":
                k, c, d = self.address(tick), choice[0], 26
            else:
                while self.window(tick, 2) == "0":
                    k = self.address(tick)
                    tick = ring.Observer.wait(self, tick, k+1)
                c, d = choice[1], 208
            _, _, width = span(self.row, start, tick, k, backend)
            station = start+6+c*(width//d)
            self.tick = monitor(self.window(tick, 6, 144), tick, station)
            if self.window(self.tick, 6) == self.window(self.tick, 149):
                raise AssertionError("upper simulation disagrees with the moving row")
        else:
            self.tick = tick
        self.window(self.tick, 2)
        return Event(head, start, tick, k, width, station, self.tick)


def check(program, word, events):
    """Compare against source states only after the observer returns."""
    base = ring.launch(0, word)
    for j, (e, (phase, tape)) in enumerate(zip(events, program.states(word, len(events)-1), strict=True)):
        data = tape[:1] or None
        lines = tuple(int(i == phase and data == "1") for i in range(3))
        tick = P*(ring.launch(j, tape)-base)
        if (e.head.tick, e.head.address, e.head.bit, e.head.lines) != (tick, j, data, lines):
            raise AssertionError(("head", e, tape))
        if data is None:
            if e.end != tick:
                raise AssertionError("empty queue advanced")
            continue
        v = program.rules[phase] if data == "1" else ""
        popped = P*(ring.launch(j+1, tape[1:])-base)
        end = P*(ring.launch(j+1, tape[1:]+v)-base)
        if (e.popped, e.end) != (popped, end):
            raise AssertionError(("incorrect return", e, popped, end))
        if v:
            k = j+max(1, len(tape)-1)
            span_value = 64*(208 if tape[1:] else 13)*16**k
            if (e.address, e.span, e.station) != (k, span_value, end+6):
                raise AssertionError(("incorrect sensor", e, k, span_value))
        elif e.station is not None:
            raise AssertionError("idle command armed a sensor")


def replay(program, word, steps=1, backend="auto", *, width=128):
    if steps < 1 or width < 1:
        raise ValueError("need a positive sample count and width")
    row = ring.encode(word, backend)
    observer = Observer(row, shuttle.bank(program), width)
    events = []
    for _ in range(steps):
        event = observer.observe(backend)
        events.append(event)
        if event.head.bit is None:
            break
    check(program, word, events)
    return ring.verify(row, observer.samples, width, backend), events


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="0,,")
    parser.add_argument("--word", default="10")
    parser.add_argument("--steps", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    device, events = replay(Program(tuple(args.rules.split(","))), args.word, args.steps, args.backend)
    print("backend", device)
    for event in events:
        print(event)
