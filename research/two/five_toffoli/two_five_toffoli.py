"""Literal Rule 30 controlled writes, reuse of both controls and a stationary debit loop."""

from dataclasses import dataclass
from functools import lru_cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.socket_add.double_tape_socket_add import HANDOFF, LOW
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.two.five_rearm.two_five_rearm import Command, compile_program, launch
from research.two.five_resume.two_five_resume import scale
from research.two.five_velocity.two_five_velocity import _trace
from research.watch_head.fork.watch_head_fork import undo


def _check(*bits):
    if any(b not in (0, 1) for b in bits):
        raise ValueError("use a single bit for each literal")


def _bits(x, w):
    return f"{x:0{w}b}"[::-1]


def _before(target, word, ticks, backend):
    return undo(ticks, target, _trace(word, ticks), backend) if target else ""


def setup(a, c, q, *, tape="", multiple=1, right="0"):
    """Return (row, tick). Only sites 0, 3 and twice the tick depend on the inputs."""
    _check(a, c, q)
    _natural(multiple)
    if not multiple:
        raise ValueError("expected a positive multiple")
    binary(tape)
    t = 1024*scale(len(tape))*multiple
    data = tape+_bits(1256018+int(a)+8*int(c), 21)+"0"*(2*t-21)+str(int(q))
    return Row(data, -len(tape), right=right), t


def gate(a, c, q, *, tape="", multiple=1, right="0", backend="auto"):
    """Sample 10 literal cells at the write and check restoration of the lower tape."""
    row, t = setup(a, c, q, tape=tape, multiple=multiple, right=right)
    _, (raw,) = sample(row, [(t, t-len(tape), len(tape)+10)], backend)
    assert raw.startswith(tape)
    return raw[-10:]


def reuse(a, c, q, any_control=True, *, target="", right="0", backend="auto"):
    """One physical run of the controlled write and a receiver using all three outputs."""
    _check(any_control)
    binary(target)
    op = 419 if any_control else 86
    tape = _before(target, op, 6, backend)+_bits(op, 9)
    row, t = setup(a, c, q, tape=tape, right=right)
    j = t-3-len(target)
    _, (first, second) = sample(row, [(t, t-len(tape), len(tape)+10),
                                      (t+6, j, 2+len(target))], backend)
    assert first.startswith(tape) and second == target+second[-2]+"1"
    return first[-10:], int(second[-2])


@dataclass(frozen=True)
class Switch:
    a: int = 0
    b: int = 0
    c: int = 0
    d: int = 0

    def __post_init__(self):
        _check(self.a, self.b, self.c, self.d)

    @property
    def code(self):
        return 6605673+(self.a << 16)+(self.b << 25)+(self.c << 26)+(self.d << 27)

    def load(self, target="", backend="auto"):
        """The inverse below site -28 is independent of every literal and the input."""
        binary(target)
        return _before(target, 6605673, 14, backend)+_bits(self.code, 28)


@dataclass(frozen=True)
class Loop:
    first: Switch
    a: Command
    second: Switch
    b: Command

    def __post_init__(self):
        if self.pad < 0:
            raise ValueError("too many digits for the chosen countdowns")

    @property
    def pad(self):
        return 1078+12928*(self.a.count+self.b.count)-8*(self.a.k+self.b.k)

    @property
    def period(self):
        return 13052+142208*(self.a.count+self.b.count)

    @classmethod
    def tuned(cls, first, a, second, b, n=0):
        _natural(a, b, n)
        k = max(0, a.bit_length()-1)//2
        j = max(0, b.bit_length()-1)//2
        m = max(0, 8*(k+j)-1078-12928*n+12927)//12928
        return cls(first, Command(n, k, a), second, Command(m, j, b))


@lru_cache(maxsize=8)
def program(loop, rounds, backend="auto"):
    """Finite suffix of the stationary controller, independent of the incoming bit."""
    _natural(rounds)
    tape = ""
    for _ in range(rounds):
        if tape and loop.pad:
            tape = undo(loop.pad, tape, "0", backend)
        tape += "0"*(2*loop.pad)
        tape = compile_program([loop.b], tape, backend)
        tape = loop.second.load(tape, backend)
        tape = compile_program([loop.a], tape, backend)
        tape = loop.first.load(tape, backend)
    assert len(tape) == rounds*loop.period
    return tape


@dataclass(frozen=True)
class Return:
    tick: int
    first: int
    low: int
    borrow: int
    second: int
    high: int
    outgoing: int


def replay(loop, q, rounds, *, flip=None, right="0", backend="auto"):
    """Read both writes and both resulting debits directly from one evolving row.

    A flip is (round, site), applied to a single literal of the first switch or its input.
    """
    x = launch(program(loop, rounds, backend), q, right)
    if flip is not None:
        r, j = flip
        if r not in range(rounds) or j not in (-12, -3, -2, -1, 0):
            raise ValueError("expected a valid round and one of the five input sites")
        flip = (r*loop.period, j)
    windows = []

    def command(d, tick, site):
        windows.append((tick, site, 2))
        base = site-d.pin+d.opening
        windows.append((tick+5911+d.opening, base+5911+200, 1))
        windows.append((tick+5922+d.opening, base+5922+182, 2))
        for i in range(1, d.k+1):
            windows.append((tick+d.opening+HANDOFF+8*i, base+HANDOFF+LOW-8*i, 7))
        windows.append((tick+d.ticks, site+d.ticks-d.cells, 2))

    for r in range(rounds):
        t = r*loop.period
        command(loop.a, t+14, -14)
        command(loop.b, t+28+loop.a.ticks, -28+loop.a.ticks-loop.a.cells)
        windows.append((t+loop.period, 0, 2))
    if not windows:
        return ()
    _, words = sample(x, windows, backend, flip=flip)
    raw = iter(words)

    def decode(d):
        bit, guard = next(raw)
        trigger = int(next(raw))
        assert guard == "1" and trigger == 1-int(bit)
        value = 3-int(next(raw), 2)
        for i in range(1, d.k+1):
            digit = next(raw)
            value += (int(digit[6])+2*int(digit[3]))*4**i
        borrow, guard = next(raw)
        assert guard == "1"
        return int(bit), value, int(borrow)

    rows = []
    for r in range(rounds):
        first, low, borrow = decode(loop.a)
        second, high, out = decode(loop.b)
        returned = next(raw)
        assert returned == str(out)+"1"
        rows.append(Return(r*loop.period, first, low, borrow, second, high, out))
    return tuple(rows)
