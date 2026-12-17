"""A just-written high digit controls the next Rule 30 arithmetic operation."""

from dataclasses import dataclass
from functools import lru_cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.socket_add.double_tape_socket_add import HANDOFF, LOW
from research.general.orbits.orbits import sample
from research.two.five_rearm.two_five_rearm import Command, compile_program, launch
from research.two.five_toffoli.two_five_toffoli import Switch
from research.two.five_velocity.two_five_velocity import _trace
from research.watch_head.fork.watch_head_fork import undo


SENSOR = 1671


@dataclass(frozen=True)
class Cmd:
    count: int
    k: int
    a: int
    cut: int = 0

    def __post_init__(self):
        _natural(self.count, self.k, self.a, self.cut)
        if not self.k or max(self.a, self.cut) > 4**self.k:
            raise ValueError("need k positive with operand and threshold at most 4**k")

    @property
    def bias(self):
        return 2*4**self.k-1-self.cut

    @property
    def debit(self):
        return Command(self.count, self.k, self.a+self.bias)

    @property
    def ticks(self):
        return self.debit.ticks+9

    @property
    def cells(self):
        return self.debit.cells+11

    def load(self, target, backend):
        # Safe for every upper row. The reference has a blank upper tail.
        if target:
            target = undo(9, target, _trace(SENSOR, 9), backend)
        return compile_program([self.debit], target+f"{SENSOR:011b}"[::-1], backend)


@dataclass(frozen=True)
class Loop:
    a: Cmd
    b: Cmd

    def __post_init__(self):
        if self.pad < 0:
            raise ValueError("extend a countdown for these digit widths")

    @property
    def pad(self):
        return 1088+12928*(self.a.count+self.b.count)-8*(self.a.k+self.b.k)

    @property
    def period(self):
        return 13066+142208*(self.a.count+self.b.count)

    @property
    def pivot(self):
        return self.a.debit.ticks

    @property
    def origin(self):
        return self.pivot-self.a.debit.cells

    @classmethod
    def tuned(cls, a, b, ca=0, cb=0, n=0):
        _natural(a, b, ca, cb, n)

        def width(u):
            return max(0, u.bit_length()-1)//2+1

        k, j = width(max(a, ca)), width(max(b, cb))
        m = max(0, 8*(k+j)-1088-12928*n+12927)//12928
        return cls(Cmd(n, k, a, ca), Cmd(m, j, b, cb))


@lru_cache(maxsize=8)
def program(loop, rounds, backend="auto"):
    """Compile a suffix of the recurrent tape without consulting the incoming bit."""
    _natural(rounds)
    tape = ""
    for _ in range(rounds):
        if tape and loop.pad:
            tape = undo(loop.pad, tape, "0", backend)
        tape += "0"*(2*loop.pad)
        tape = Switch(1).load(tape, backend)
        tape = loop.b.load(tape, backend)
        tape = loop.a.load(tape, backend)
    assert len(tape) == loop.period*rounds
    return tape


@dataclass(frozen=True)
class Write:
    incoming: int
    trigger: int
    opened: int
    closed: int
    value: int
    borrow: int
    high: int
    sensor: int


@dataclass(frozen=True)
class Return:
    tick: int
    a: Write
    b: Write
    outgoing: int


def replay(loop, q, rounds, *, edit=None, backend="auto", right="0"):
    """Read the two writes and the sensor outputs in a single physical run.

    Optional edit=i toggles the just-written high bit of A on return i.
    The raw observation at the intervention tick precedes the toggle.
    """
    row = launch(program(loop, rounds, backend), q, right)
    flip = None
    if edit is not None:
        _natural(edit)
        if edit >= rounds:
            raise ValueError("choose an existing round for the edit")
        flip = (loop.period*edit+loop.pivot, loop.origin+3)
    windows = []

    def command(u, t, j):
        d = u.debit
        base = j-d.pin+d.opening
        windows.append((t, j, 2))
        windows.append((t+d.opening, base+182, 2))
        windows.append((t+d.opening+5911, base+5911+200, 1))
        windows.append((t+d.opening+5922, base+5922+182, 2))
        for i in range(1, d.k+1):
            tick, site = t+d.opening+HANDOFF+8*i, base+HANDOFF+LOW-8*i
            windows.extend(((tick-8, site-8, 7), (tick, site, 7)))
        windows.append((t+u.ticks, j+u.ticks-u.cells, 2))

    for i in range(rounds):
        t = i*loop.period
        command(loop.a, t, 0)
        command(loop.b, t+loop.a.ticks, loop.a.ticks-loop.a.cells)
        windows.append((t+loop.period, 0, 2))
    if not windows:
        return ()
    _, words = sample(row, windows, backend, flip=flip)
    raw = iter(words)

    def digit(word):
        return int(word[6])+2*int(word[3])

    def decode(u):
        incoming, guard = next(raw)
        assert guard == "1"
        opened = 3-int(next(raw), 2)
        trigger = int(next(raw))
        closed = 3-int(next(raw), 2)
        for i in range(1, u.k+1):
            before, after = next(raw), next(raw)
            opened += digit(before)*4**i
            closed += digit(after)*4**i
        sensor, guard = next(raw)
        assert guard == after[1] == "1"
        return Write(int(incoming), trigger, opened, closed, max(0, closed-u.bias),
                     int(after[0]), int(after[3]), int(sensor))

    result = []
    for i in range(rounds):
        a, b = decode(loop.a), decode(loop.b)
        bit, guard = next(raw)
        assert guard == "1" and a.sensor == b.incoming
        result.append(Return(i*loop.period, a, b, int(bit)))
    return tuple(result)
