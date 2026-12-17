"""Packed replay of the persistent eight-phase Track compiler.

The compiler stores only the finite layout and the current binary word as
a shared concatenation tree. The independent clock replay runs literal
commands on small examples, returning dates of the external Queue reader.
"""
from research.compass_queue.overview.compass_queue import body, header
from research.compass.tally.compass_tally import Board
from research.double_relay.bobbin_script_deck import double_relay_bobbin_script_deck as deck
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch import latch, replay
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout as Plain
from research.double_relay_bobbin_track.symbolic import double_relay_bobbin_track_symbolic as symbolic
from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_symbolic import Builder, Result, Word
from research.track.clock.track_clock import Pulse, detect


class Layout(Plain):
    """Two extra addresses restore the leading zero and its descendants."""

    def __init__(self, table):
        super().__init__(table)
        self.head = len(self.symbols)
        self.aux = self.head + 1
        b = 2 << (self.aux+1).bit_length()
        if b != self.B:
            self.B = b
            self.lanes = {k: (2*m, 2*off) for k, (m, off) in self.lanes.items()}
            self.width = tuple(self._width(s) for s in self.symbols)
            self.N = 16*b*max(sum(self.width[t]+1 for t in self._parts(l, s))
                              for l in self.lanes for s in self.symbols if self.ok(l, s))
        self.symbols = range(self.aux+1)
        self.width += (16*b, 16*b)

    def ok(self, lane, s):
        if s < 3*len(self.table)+3:
            return super().ok(lane, s)
        return s in (self.head, self.aux) and lane in ("even", "before", "stop")

    def payload(self, lane, s):
        if s < self.head:
            return super().payload(lane, s)
        if not self.ok(lane, s):
            raise ValueError("unused lane")
        m, _ = self.lanes[lane]
        n, w = self.N//m, 16*self.B
        if lane == "stop":
            return (-n,)
        d = w//m
        shave = int(s == self.head)
        k = n+d-2*(w+1)+shave
        runs = (shave-s, 1, s-w, k, -self.aux, 1, self.aux-w+d)
        if k < 0 or sum(map(abs, runs)) != n:
            raise AssertionError("header length")
        return tuple(r for r in runs if r)

    def rule_bit(self, phase, i):
        if phase in (4, 5):
            start = 0 if phase == 4 else 8*(self.N-1)
            if start <= i < start+12:
                return int(i == start+6)
        return super().rule_bit(phase, i)


def panel(layout, word):
    """Prefix the initial packed body by one leading frame."""
    b = Builder(layout.N)
    s = layout.head
    return b.join((b.run(-s), b.run(1), b.run(s-16*layout.B), word))


def initial(layout, letters):
    return panel(layout, symbolic.initial(layout, letters))


def advance(layout, root):
    """Through the next selection with no controller or phase instruction."""
    out, sweeps, commands = symbolic.advance(layout, root)
    b = Builder(layout.N)
    return Result(b.join((b.run(-1), out)), sweeps, commands)


def settle(root):
    """All zeros to the first phase-zero singleton at sweep boundaries."""
    if root.blocks or not root.bits:
        raise ValueError("expected nonempty zero word")
    phase = sweeps = commands = 0
    n = root.bits
    while n > 1 or phase:
        commands += 20*n
        sweeps += 1
        phase ^= n % 2
        n = (n+1)//2
    return Result(Word(1), sweeps, commands)


def script(table, state, limit):
    """Replay the same eight appendants for every finite two-counter input."""
    deck.validate(table, state)
    layout = Layout(deck.rows())
    counts = state.x, state.y, state.pc
    root = panel(layout, deck.initial(layout, 0, counts, deck.tape(table)))
    sweeps = commands = 0
    yield 0, Result(root, 0, 0)
    for tick in range(1, limit+1):
        root, ds, dc = advance(layout, root)
        sweeps += ds
        commands += dc
        if not root.blocks:
            root, ds, dc = settle(root)
            yield tick, Result(root, sweeps+ds, commands+dc)
            return
        yield tick, Result(root, sweeps, commands)


def clock(payload, word, commands=256):
    """Independent literal replay of external Queue launch and read dates."""
    if commands < 0:
        raise ValueError("negative command limit")
    program = latch(payload).program
    period = Board(0, header(program)).P
    extent, elapsed, scale = 24*len(word), 0, 1
    widths = [body(r) for r in program.rules]
    bits = replay(payload, word, commands+1).bits
    for i, bit in enumerate(bits):
        yield Pulse(period*elapsed, period*(elapsed+3*scale), bit)
        if bit == "1":
            elapsed += scale + (widths[i % 8] << extent)
            extent += 3*len(program.rules[i % 8])
        else:
            elapsed += 3*scale
        scale <<= 3


if __name__ == "__main__":
    layout = Layout(deck.rows())
    print("bank", layout.N, "appendants", layout.lengths, "total", sum(layout.lengths))
    for i, step in script((("halt",),), deck.State(0, 0, 0), 12):
        print(i, "sweeps", step.sweeps, "CTS commands", step.commands, "bits", step.word.bits)
    for word in ("00000", "00100"):
        pulses = tuple(clock("010", word, 400))
        print(word, "launch notices", tuple(detect(p.launch for p in pulses)))
        print(word, "read notices", tuple(detect(p.read for p in pulses)))
