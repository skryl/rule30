"""An external unit-speed cursor in place of the Ring survivor comparison."""

import argparse
from dataclasses import dataclass

from research.compass.ring import compass_ring as ring
from research.general.rule30.rule30 import Program
from research.watch_head.pilot.watch_head_pilot import BASE, P


def half(v):
    return (ring.body("0"+v)-202)//2


def bank(program):
    if len(program.rules) != 3:
        raise ValueError("need three entries")
    return tuple((ring.body(v)-12, half(v)) if v else None for v in program.rules)


def position(a, b, t):
    """Signed coordinate in ordinary sites. Both durations count ordinary ticks."""
    if t <= a:
        return t
    if t <= a+b:
        return 2*a-t
    return t-2*b


@dataclass(frozen=True)
class Event:
    head: ring.Launch
    popped: int
    address: int
    turns: tuple[int, ...]
    count: int
    end: int


class Observer(ring.Observer):
    """Forward-only readings. The verification log never supplies a past value."""

    def window(self, tick, r, n=1):
        if tick < self.current:
            raise AssertionError("observer attempted to consult a past row")
        bits = super().window(tick, r, n)
        self.cache = {tick: self.cache[tick]}
        return bits

    def wait(self, tick, j, direction=0):
        target = "0"*(ring.distance(4*j)-3)+"1"
        while True:
            self.cursor += direction*P
            tick += P
            if self.band(tick, j) == target:
                return tick

    def address(self, tick):
        j = 0
        while self.window(tick, -ring.distance(4*j)) == "0":
            j += 1
        if self.band(tick, j) != "0"*(ring.distance(4*j)-3)+"1":
            raise AssertionError("unrecognized address")
        return j

    def observe(self):
        head = self.launch(self.tick)
        self.cursor = 0
        j = head.address
        if head.bit is None:
            return Event(head, self.tick, j, (), 0, self.tick)
        choice = self.table[head.lines.index(1)] if any(head.lines) else None
        t = start = self.wait(self.tick, j+1)
        turns = ()
        count = 0
        if choice is not None:
            if self.window(t, 2) == "1":
                j = self.address(t)
                count = choice[0]
                for _ in range(count):
                    t = self.wait(t, j)
            else:
                while self.window(t, 2) == "0":
                    j = self.address(t)
                    t = self.wait(t, j+1, 1)
                first = t
                count = choice[1]
                for _ in range(count):
                    t = self.wait(t, j, -1)
                turns = first, t
                if self.cursor >= 0:
                    raise AssertionError("no positive return to the origin")
                while self.cursor < 0:
                    self.cursor += 1
                    t += 1
        self.tick = t
        self.window(t, 2)
        return Event(head, start, j, turns, count, t)


def check(program, word, events):
    base = ring.launch(0, word)
    states = program.states(word, len(events)-1)
    for j, (event, (phase, tape)) in enumerate(zip(events, states, strict=True)):
        head = tape[:1] or None
        lines = tuple(int(k == phase and head == "1") for k in range(3))
        if (event.head.bit, event.head.lines, event.head.address) != (head, lines, j):
            raise AssertionError(("head mismatch", j, tape, event))
        if not head:
            if event.end != event.head.tick:
                raise AssertionError("empty launch advanced")
            continue
        v = program.rules[phase] if head == "1" else ""
        end = P*(ring.launch(j+1, tape[1:]+v)-base)
        if end != event.end:
            raise AssertionError(("wrong launch", end, event))
        if bool(event.turns) != bool(v and tape[1:]):
            raise AssertionError("unexpected reversal")
        if event.turns:
            a, z = event.turns
            if (not event.popped < a < z < end or
                    position(a-event.popped, z-a, end-event.popped) != 0):
                raise AssertionError(("bad cursor", event))


def replay(program, word, steps=1, backend="auto", *, clip=False, width=128):
    if steps < 1 or width < 1:
        raise ValueError("need a positive sample count and width")
    if clip:
        t = P*ring.launch(0, word)+1
        x = ring.clipped(BASE, t, width)
        ring.verify(BASE, {(t, -width, width+150): x.data}, width, backend)
    else:
        x = ring.encode(word, backend)
    obs = Observer(x, bank(program), width)
    events = []
    for _ in range(steps):
        event = obs.observe()
        events.append(event)
        if event.head.bit is None:
            break
    check(program, word, events)
    return ring.verify(x, obs.samples, width, backend), events


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="0,,")
    parser.add_argument("--word", default="10")
    parser.add_argument("--steps", type=int, default=3)
    parser.add_argument("--clip", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    device, events = replay(Program(tuple(args.rules.split(","))), args.word, args.steps,
                            args.backend, clip=args.clip)
    print("backend", device)
    for event in events:
        print(event)
