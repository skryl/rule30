"""Repeating rightward readers with an independently compiled cyclic rail."""

import argparse
from dataclasses import dataclass

from watch_duet import GENERATORS, MASK, WORDS, bits, encode, integer, segments
from watch_ray import LOADER, duration, hop, key, width, wire
from watch_vault import Cell, TURN, inverse


LOW = 0xB4890FC80073757
HIGH = 0x123CD490FC80073757
HIDE = ((TURN,)*2 + ((b"", bits(38482016704505, 46)), (b"\1", b"")) + (TURN,)*18)
CHARGE = LOADER + segments("S") + ((b"", bits(33, 6)),)
HIDDEN_TABLES = {"0": "3333", "1": "1111", "~": "2301", "=": "0123"}


def history(x, n):
    out = []
    for _ in range(n):
        out.append(key(x))
        x = hop(x)
    return tuple(out)


FRONT = history(LOW, 34)


def hidden_parts(gate):
    if gate not in HIDDEN_TABLES:
        raise ValueError("gates are 0, 1, = or ~")
    return LOADER + segments(encode([HIDDEN_TABLES[gate]])) + HIDE


@dataclass(frozen=True)
class Head:
    pre: bytes
    history: tuple
    parts: tuple

    @property
    def span(self):
        return len(self.pre)+width(self.parts)-len(self.history)

    @property
    def ticks(self):
        return len(self.history)+duration(self.parts)

    def route(self, left):
        mid = inverse(self.parts, left)
        return (self.pre+wire(self.history, mid))[:len(left)]


def hidden(gate):
    return Head(b"", FRONT, hidden_parts(gate))


def channel(delay, arg):
    if delay < 0 or arg not in (0, 1):
        raise ValueError("use a nonnegative delay and one bit")
    n = 2*delay+1
    return Head(bytes([arg])+bytes(2*n), ((0, 0),)*n, ((b"", b"\1"),)+CHARGE)


def route(heads, left):
    for head in reversed(heads):
        left = head.route(left)
    return left


def cyclic_rail(heads, size):
    """Each inverse pass fixes at least another span of the final answer."""
    if size < 0 or not heads:
        raise ValueError("need a nonempty program and a nonnegative size")
    step = sum(c.span for c in heads)
    left = b""
    while len(left) < size:
        left = route(heads, left+bytes(min(step, size-len(left))))
    return left


class Orbit:
    def __init__(self, heads, rounds, x):
        if not heads or rounds < 1 or x < 0:
            raise ValueError("need a nonempty program, positive rounds and a nonnegative word")
        self.base = 0
        self.tick = 0
        self.margin = rounds*sum(c.span+c.ticks for c in heads)+10
        left = cyclic_rail(heads, self.margin+1)
        self.row = integer(left[::-1]) | x << len(left)

    def cell(self, k):
        return Cell(self.tick, self.base+k, self.row >> (self.margin+self.base+k) & 1)

    def step(self):
        self.row = self.row << 1 ^ (self.row | self.row >> 1)
        self.tick += 1

    def parts(self, sections):
        for head, pulses in sections:
            self.base -= len(head)
            if head:
                assert self.payload() & ((1 << len(head))-1) == integer(head[::-1])
            for c in pulses:
                assert self.cell(0).bit == c
                self.step()

    def payload(self):
        return self.row >> (self.margin+self.base+1)

    def pair(self, q):
        assert self.payload() & MASK == WORDS[q]
        assert self.cell(4).bit+2*self.cell(36).bit == q

    def read(self, symbols):
        for k in symbols:
            assert key(self.payload()) == k
            self.step()
            self.base += 1


@dataclass(frozen=True)
class HiddenVisit:
    stored: Cell
    active: Cell
    loaded: Cell
    written: Cell
    next: Cell


def replay_hidden(gates, rounds=1, *, initial=0, extra=0, change=None):
    if initial not in (0, 1) or extra < 0:
        raise ValueError("use one initial bit and a nonnegative suffix")
    if change is not None and not 0 <= change < rounds*len(gates):
        raise ValueError("choose one in-range stored zero")
    x = LOW | initial << 50 | extra << 60
    z = Orbit(tuple(map(hidden, gates)), rounds, x)
    out = []
    value = initial
    for j, g in enumerate(gates*rounds):
        if j == change:
            if value:
                raise ValueError("choose one in-range stored zero")
            z.row ^= 1 << (z.margin+z.base+51)
            value = 1
        z.pair(2)
        assert z.payload() % 2**50 == LOW % 2**50
        stored = z.cell(51)
        assert z.cell(47).bit == 0 and stored.bit == value
        z.read(FRONT)
        active = z.cell(1)
        assert active.bit == value
        z.parts(LOADER)
        q = 1 if value else 3
        z.pair(q)
        loaded = z.cell(36)
        for op in encode([HIDDEN_TABLES[g]]):
            z.parts(segments(op))
            q = int(GENERATORS[op][q])
            z.pair(q)
        written = z.cell(36)
        value = 1-written.bit
        z.parts(HIDE)
        z.pair(2)
        new = z.cell(51)
        assert z.cell(47).bit == 0 and new.bit == value
        assert z.payload() % 2**(70 if value else 60) == (HIGH if value else LOW)
        out.append(HiddenVisit(stored, active, loaded, written, new))
    return tuple(out)


@dataclass(frozen=True)
class ChannelVisit:
    pulse: Cell
    argument: Cell
    before: Cell
    gate: Cell
    loaded: Cell
    exposed: Cell
    next: Cell


def replay_channel(commands, rounds=1, *, initial=0, extra=0):
    if initial not in (0, 1) or extra < 0:
        raise ValueError("use one initial bit and a nonnegative suffix")
    commands = tuple(commands)
    heads = tuple(channel(*c) for c in commands)
    z = Orbit(heads, rounds, initial | extra << 1)
    out = []
    value = initial
    for delay, arg in commands*rounds:
        n = 2*delay+1
        pulse, operand, before = z.cell(-2*n-1), z.cell(0), z.cell(1)
        assert pulse.bit == 1 and operand.bit == arg and before.bit == value
        for k in range(n+1):
            assert z.cell(-2*(n-k)-1).bit == 1
            assert not (z.row >> (z.margin+z.base-2*(n-k))) % (1 << (2*(n-k)))
            assert z.cell(0).bit == arg and (z.cell(1).bit | arg) == (value | arg)
            z.step()
            z.base -= 1
        gate = z.cell(1)
        value = 1-(value | arg)
        assert gate.bit == value
        z.parts(LOADER)
        z.pair(1 if value else 3)
        loaded = z.cell(36)
        z.parts(segments("S"))
        z.pair(1 if value else 2)
        exposed = z.cell(4)
        z.parts(CHARGE[-1:])
        new = z.cell(1)
        assert exposed.bit == new.bit == value
        out.append(ChannelVisit(pulse, operand, before, gate, loaded, exposed, new))
    return tuple(out)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("program", nargs="+", help="a gate word (=, ~, 0, 1) or delay,bit pairs")
    p.add_argument("--rounds", type=int, default=1)
    p.add_argument("--initial", type=int, choices=(0, 1), default=0)
    p.add_argument("--extra", type=lambda x: int(x, 0), default=0)
    p.add_argument("--change", type=int, help="flip just this stored zero in the hidden program")
    a = p.parse_args()
    try:
        if len(a.program) == 1 and "," not in a.program[0]:
            visits = replay_hidden(a.program[0], a.rounds, initial=a.initial, extra=a.extra,
                                   change=a.change)
            print("stored     active     loaded     rewritten     next      (tick/site/bit)")
        else:
            if a.change is not None:
                p.error("--change requires a hidden program")
            commands = [tuple(map(int, part.split(","))) for part in a.program]
            if any(len(pair) != 2 for pair in commands):
                p.error("expected delay,bit pairs")
            visits = replay_channel(commands, a.rounds, initial=a.initial, extra=a.extra)
            print("pulse   arg   before   NOR   loaded   exposed   next     (tick/site/bit)")
    except ValueError as error:
        p.error(str(error))
    for row in visits:
        print("   ".join(map(str, vars(row).values())))


if __name__ == "__main__":
    main()
