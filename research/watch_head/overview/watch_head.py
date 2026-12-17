"""Repeating rightward readers with an independently compiled cyclic rail."""

import argparse
from dataclasses import dataclass

from research.general.orbits import orbits
from research.general.rule30.rule30 import Row
from research.watch.duet.watch_duet import GENERATORS, MASK, WORDS, Layout, bits, encode, integer, segments
from research.watch.far.watch_far import BLOCK, commands, pack
from research.watch.program.watch_program import STABLE, plan
from research.watch.relay.watch_relay import outward
from research.watch.store.watch_store import apply, assemble, left_cone
from research.general.watched.watched import locked
from research.watch.ray.watch_ray import LOADER, duration, hop, key, width, wire
from research.watch.vault.watch_vault import Cell, TURN, inverse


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
    """Emit the fixed point one column at a time, with no iteration cutoff.

    In the simultaneous equations for the rail a stationary pulse always
    delays its input by at least one site. A pure prefix does likewise.
    A moving scan can depend on the *current* incoming bit. Resolve those
    scans after collecting all delayed outputs, before the delayed updates.
    """
    if size < 0 or not heads:
        raise ValueError("need a nonempty program and a nonnegative size")
    sections = []
    readers = []
    for head in heads:
        i = len(sections)
        for h, p in head.parts:
            if h or p:
                sections.append((integer(h) if h else 0, len(h)-1,
                                 integer(p) if p else 0, 0, len(p)-1))
        if len(sections) == i:
            raise ValueError("each reader needs a pulse or insert")
        a = sum(x << j for j, (x, _) in enumerate(head.history))
        b = sum(x << j for j, (_, x) in enumerate(head.history))
        readers.append([i, integer(head.pre) if head.pre else 0, len(head.pre)-1,
                        a, b, len(head.history), (1 << len(head.history))-1])
    out = bytearray()
    for _ in range(size):
        shown = [(h if k >= 0 else a) & 1 for h, k, a, _, _ in sections]
        for reader in readers:
            i, h, k, a, b, n, mask = reader
            c = a | b | (shown[i] << n)
            shift = 1
            while shift <= n:
                c ^= c >> shift
                shift *= 2
            shown[i] = (h if k >= 0 else c) & 1
            if k >= 0:
                reader[1] = h >> 1 | (c & 1) << k
            reader[3], reader[4] = c & mask, a
        out.append(shown[0])
        shown.append(shown[0])
        for i, (h, k, a, b, top) in enumerate(sections):
            incoming = shown[i+1]
            if k >= 0:
                h = h >> 1 | ((a & 1) if top >= 0 else incoming) << k
            c = (a >> 1 | incoming << top) ^ (a | b) if top >= 0 else 0
            sections[i] = h, k, c, a, top
    return bytes(out)


def layout(heads, ops=""):
    """A finite train, including its terminal reader, on the fixed wall."""
    assemble(ops)
    elapsed = sum(h.ticks for h in heads)
    if elapsed % 2 or not heads:
        raise ValueError("need even total duration and a terminal reader")
    blocks = 2*((elapsed+2)//3)+2
    origin = sum(h.span for h in heads)+12*blocks
    extent = origin+186*(elapsed//2)+155*(3*blocks+9+10*len(ops))
    return Layout(origin, elapsed, blocks, elapsed+30*blocks+30, extent)


def rail(heads, ops="", size=None):
    info = layout(heads, ops)
    if size is None:
        size = info.extent
    if size < 0:
        raise ValueError("negative controller length")
    wall = left_cone(commands(info.blocks-2, ops), size)
    return route(heads, (outward(BLOCK, 12)*info.blocks+wall)[:size])


def terminal(history):
    return Head(b"", history, LOADER+segments("S"))


@dataclass(frozen=True)
class Trace:
    visits: tuple
    accumulator: tuple
    first: int | None
    stable: int | None


class Orbit:
    def __init__(self, heads, rounds, x, ops=None):
        if not heads or rounds < 1 or x < 0:
            raise ValueError("need a nonempty program, positive rounds and a nonnegative word")
        self.base = 0
        self.tick = 0
        self.ops = ops
        if ops is None:
            self.margin = rounds*sum(c.span+c.ticks for c in heads)+10
            left = cyclic_rail(heads, self.margin+1)
        else:
            if rounds != 1:
                raise ValueError("choose either a finite program or cyclic repetition")
            self.info = layout(heads, ops)
            self.base = self.info.origin
            self.margin = self.info.deadline+100*len(ops)+65
            left = rail(heads, ops, self.margin+self.base+1)
        self.row = integer(left[::-1]) | x << len(left)

    def cell(self, k):
        return Cell(self.tick, self.base+k, self.row >> (self.margin+self.base+k) & 1)

    def step(self):
        if self.ops is not None:
            assert self.row >> self.margin & 3 != 2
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

    def finish(self, last, expected, visits):
        self.read(last.history)
        assert self.cell(1).bit == expected
        self.parts(last.parts)
        self.pair(1 if expected else 2)
        m = self.info
        assert self.tick == m.elapsed and self.base == 12*m.blocks
        assert self.row >> (self.margin+1) == pack(m.blocks, self.payload())
        ops = self.ops
        controls = plan(commands(m.blocks-2, ops))
        states = []
        for c in controls:
            assert self.row >> self.margin & 1 == c
            dt = self.tick - m.deadline
            if 0 <= dt <= 100*len(ops) and dt % 100 == 0:
                w = self.row >> (self.margin+2)
                assert not (self.row >> (self.margin+1) & 1) and locked(w)
                assert w & 1 == expected
                states.append(Cell(self.tick, 2, expected))
                expected = apply((ops+"?")[dt//100], expected)
            self.step()
            if expected is None:
                assert self.row >> self.margin & 3 == 2
                return Trace(tuple(visits), tuple(states), self.tick, None)
        assert self.row >> self.margin & 3 != 2
        assert (self.row >> (self.margin+1) & 8191) in STABLE
        return Trace(tuple(visits), tuple(states), None, self.tick)


@dataclass(frozen=True)
class HiddenVisit:
    stored: Cell
    active: Cell
    loaded: Cell
    written: Cell
    next: Cell


def replay_hidden(gates, rounds=1, *, initial=0, extra=0, change=None, ops=None):
    if initial not in (0, 1) or extra < 0:
        raise ValueError("use one initial bit and a nonnegative suffix")
    if change is not None and not 0 <= change < rounds*len(gates):
        raise ValueError("choose one in-range stored zero")
    x = LOW | initial << 50 | extra << 60
    heads = tuple(map(hidden, gates))
    last = terminal(FRONT)
    z = Orbit(heads if ops is None else heads+(last,), rounds, x, ops)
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
    return tuple(out) if ops is None else z.finish(last, value, out)


@dataclass(frozen=True)
class ChannelVisit:
    pulse: Cell
    argument: Cell
    before: Cell
    gate: Cell
    loaded: Cell
    exposed: Cell
    next: Cell


def replay_channel(commands, rounds=1, *, initial=0, extra=0, ops=None):
    if initial not in (0, 1) or extra < 0:
        raise ValueError("use one initial bit and a nonnegative suffix")
    commands = tuple(commands)
    heads = tuple(channel(*c) for c in commands)
    last = terminal(())
    z = Orbit(heads if ops is None else heads+(last,), rounds, initial | extra << 1, ops)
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
    return tuple(out) if ops is None else z.finish(last, value, out)


def check_cycle(heads, x, visits, backend="auto"):
    """Cross-check a cyclic, unedited trace with the shrinking-cone runner."""
    cells = sorted((c for visit in visits for c in vars(visit).values()), key=lambda c: c.tick)
    size = 1+max(c.tick-c.site for c in cells)
    left = cyclic_rail(heads, size)
    assert route(heads, left) == left
    word = left[::-1]+bits(x, x.bit_length())
    row = Row(word.translate(bytes.maketrans(b"\0\1", b"01")).decode(), 1-size)
    name, values = orbits.sample(row, [(c.tick, c.site, 1) for c in cells], backend)
    assert values == [str(c.bit) for c in cells]
    return name, len(cells)


def check_terminal(heads, x, ops, trace, backend="auto"):
    """Check every detector tick, every reported gate and the final certificate."""
    last = trace.first if trace.first is not None else trace.stable
    if last is None or trace.first is not None and trace.stable is not None:
        raise ValueError("need a finite hit time or a silence certificate")
    cells = [c for visit in trace.visits for c in vars(visit).values()]
    cells.extend(trace.accumulator)
    info = layout(heads, ops)
    size = info.origin+1+max([last]+[c.tick-c.site for c in cells])
    left = rail(heads, ops, size)
    word = left[::-1]+bits(x, x.bit_length())
    row = Row(word.translate(bytes.maketrans(b"\0\1", b"01")).decode(), info.origin+1-size)
    windows = [(t, 0, 2, "alarm") for t in range(last+1)]
    windows.extend((c.tick, c.site, 1, str(c.bit)) for c in cells)
    if trace.stable is not None:
        windows.append((last, 1, 13, "stable"))
    windows.sort()
    name, values = orbits.sample(row, [w[:3] for w in windows], backend)
    for (tick, site, _, tag), raw in zip(windows, values):
        if tag == "alarm":
            correct = (raw == "01") == (tick == trace.first)
        elif tag == "stable":
            correct = int(raw[::-1], 2) in STABLE
        else:
            correct = raw == tag
        if not correct:
            raise AssertionError((tick, site, tag, raw))
    return name, len(windows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("program", nargs="+", help="a gate word (=, ~, 0, 1) or delay,bit pairs")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--rounds", type=int, default=1)
    mode.add_argument("--ops", help="finite program, then NAND accumulator and stationary detector")
    p.add_argument("--check", action="store_true", help="cross-check an unedited orbit with orbit_fast")
    p.add_argument("--initial", type=int, choices=(0, 1), default=0)
    p.add_argument("--extra", type=lambda x: int(x, 0), default=0)
    p.add_argument("--change", type=int, help="flip just this stored zero in the hidden program")
    a = p.parse_args()
    try:
        if a.check and a.change is not None:
            p.error("--check requires an unedited program")
        if len(a.program) == 1 and "," not in a.program[0]:
            visits = replay_hidden(a.program[0], a.rounds, initial=a.initial, extra=a.extra,
                                   change=a.change, ops=a.ops)
            if a.check:
                heads = tuple(map(hidden, a.program[0]))
                last = terminal(FRONT)
                x = LOW | a.initial << 50 | a.extra << 60
            print("stored     active     loaded     rewritten     next      (tick/site/bit)")
        else:
            if a.change is not None:
                p.error("--change requires a hidden program")
            commands = [tuple(map(int, part.split(","))) for part in a.program]
            if any(len(pair) != 2 for pair in commands):
                p.error("expected delay,bit pairs")
            visits = replay_channel(commands, a.rounds, initial=a.initial, extra=a.extra, ops=a.ops)
            if a.check:
                heads = tuple(channel(*c) for c in commands)
                last = terminal(())
                x = a.initial | a.extra << 1
            print("pulse   arg   before   NOR   loaded   exposed   next     (tick/site/bit)")
    except ValueError as error:
        p.error(str(error))
    for row in visits if a.ops is None else visits.visits:
        print("   ".join(map(str, vars(row).values())))
    if a.ops is not None:
        for cell in visits.accumulator:
            print(f"accumulator {cell}")
        if visits.first is not None:
            print(f"first 01 at tick {visits.first}")
        else:
            print(f"permanent silence certified at tick {visits.stable}")
    if a.check:
        if a.ops is None:
            backend, count = check_cycle(heads, x, visits)
        else:
            backend, count = check_terminal(heads+(last,), x, a.ops, visits)
        print(f"{backend} verified {count} windows")


if __name__ == "__main__":
    main()
