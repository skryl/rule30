"""A guarded bit controls Compass growth. Physical subtraction can then restart at site zero."""

from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import stock
from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.socket_add.double_tape_socket_add import HANDOFF, LOW
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.two.five_rearm.two_five_rearm import Command, compile_program, launch
from research.watch_head.fork.watch_head_fork import undo

WORD = 6805201953411600881478054024589446163854737619
HEADER = f"{WORD:0156b}"[::-1]


def _trace(value, ticks):
    border = []
    for _ in range(ticks):
        border.append(str(value & 3))
        value ^= (value >> 1) | (value >> 2)
    return "".join(border)


def _load(target, backend):
    return undo(78, target, _trace(WORD, 78), backend)+HEADER


@lru_cache(maxsize=8)
def _growing(commands, backend):
    # Velocity.growing.fixed gives a finite inverse length, independent
    # of how many Compass observations will eventually be requested.
    ticks = 78+sum(d.ticks for d in commands)
    cells = 143+sum(d.cells for d in commands)
    depth = 24*ticks
    lower = _load(_stock(-depth-13, depth), backend)
    tape = compile_program(commands, lower, backend)
    start = cells-11*ticks-len(tape)
    expected = _stock(start, len(tape))
    i = next(i for i, pair in enumerate(zip(tape, expected)) if pair[0] != pair[1])
    return tape[i:], _stock(start+i-101, 101)[::-1]


def growing(q, commands=(), backend="auto", right="0"):
    """A single ultimately periodic row for all positive observations."""
    tape, left = _growing(tuple(commands), backend)
    row = launch(tape, q, right)
    return Row(row.data, row.start, left, right)


def _windows(tick, site, m):
    return [(tick+78+820*i, site-65-120*i, 202*i) for i in range(1, m+1)]


def _measure(word):
    """Decode a marker from the physical record without the input bit."""
    if packed(word[:25]) == 20123965:
        return 0
    first = next(i for i, bit in enumerate(word) if int(bit) != stock(i))
    value, rem = divmod(first+2, 202)
    assert not rem and value > 0 and packed(word[first-3:first+2]) == 17
    return value


def growth(q, m, commands=(), backend="auto", right="0"):
    """Read marker positions in one exact cone after the optional arithmetic prefix."""
    _natural(m)
    if m == 0:
        return ()
    commands = tuple(commands)
    x = growing(q, commands, backend, right)
    t = sum(d.ticks for d in commands)
    w = sum(d.cells for d in commands)
    _, words = sample(x, _windows(t, t-w, m), backend)
    return tuple(map(_measure, words))


@dataclass(frozen=True)
class Loop:
    a: Command
    b: Command
    m: int

    def __post_init__(self):
        _natural(self.m)
        if not self.m or self.pad < 0:
            raise ValueError("need positive growth limit and nonnegative drift before padding")

    @property
    def pad(self):
        return 1044+12928*(self.a.count+self.b.count)-8*(self.a.k+self.b.k)-120*self.m

    @property
    def period(self):
        return 13072+142208*(self.a.count+self.b.count)+700*self.m

    @classmethod
    def tuned(cls, a, b, m, n=0):
        """Minimal digit widths and the shortest second countdown for limit m > 0."""
        _natural(a, b, m, n)
        k = max(0, a.bit_length()-1)//2
        j = max(0, b.bit_length()-1)//2
        r = max(0, 8*(k+j)+120*m-1044-12928*n+12927)//12928
        return cls(Command(n, k, a), Command(r, j, b), m)


def _velocity(m, target, backend):
    # The four-tick reader uses the command 0101. Its final three
    # cells are already in the Compass record, for every magnitude.
    boundary = undo(4, target, _trace(10, 4), backend)+"0"
    ray = -940*m
    border = "".join(str(stock(ray, t)+2*stock(ray+1, t)) for t in range(101))
    left = undo(820*m, boundary, border, backend)
    return _load(left+_stock(ray, -ray-13), backend)


def program(loop, rounds, backend="auto"):
    """Finite suffix of the one infinite stationary program, independent of q."""
    _natural(rounds)
    tape = ""
    for _ in range(rounds):
        if tape and loop.pad:
            tape = undo(loop.pad, tape, "0", backend)
        tape += "0"*(2*loop.pad)
        tape = compile_program([loop.b], tape, backend)
        tape = _velocity(loop.m, tape, backend)
        tape = compile_program([loop.a], tape, backend)
    assert len(tape) == rounds*loop.period
    return tape


@dataclass(frozen=True)
class Return:
    tick: int
    trigger: int
    low: int
    borrow: int
    counts: tuple[int, ...]
    zero: int
    high: int
    outgoing: int


def replay(loop, q, rounds, *, backend="auto", flip=None, right="0"):
    """One cone with optional intervention at (round number, site zero).

    The trigger is sampled at the low subtraction after the intervention.
    The incoming return itself is read just before any flip at that tick.
    """
    x = launch(program(loop, rounds, backend), q, right)
    if flip is not None:
        _natural(flip)
        if flip >= rounds:
            raise ValueError("flip must precede the final return")
        flip = (flip*loop.period, 0)

    windows = []

    def command(d, tick, site):
        base = site-d.pin+d.opening
        windows.append((tick+5911+d.opening, base+5911+200, 1))
        windows.append((tick+5922+d.opening, base+5922+182, 2))
        for i in range(1, d.k+1):
            windows.append((tick+d.opening+HANDOFF+8*i, base+HANDOFF+LOW-8*i, 7))
        windows.append((tick+d.ticks, site+d.ticks-d.cells, 2))

    t, s = loop.a.ticks, loop.a.ticks-loop.a.cells
    for j in range(rounds):
        t0 = j*loop.period
        command(loop.a, t0, 0)
        windows.extend(_windows(t0+t, s, loop.m))
        command(loop.b, t0+t+82+820*loop.m, s-62-120*loop.m)
        windows.append((t0+loop.period, 0, 2))
    if not windows:
        return ()
    _, words = sample(x, windows, backend, flip=flip)
    raw = iter(words)

    def decode(d):
        trigger = int(next(raw))
        value = 3-int(next(raw), 2)
        for i in range(1, d.k+1):
            digit = next(raw)
            value += (int(digit[6])+2*int(digit[3]))*4**i
        bit, guard = next(raw)
        assert guard == "1"
        return trigger, value, int(bit)

    result = []
    for j in range(rounds):
        trigger, lo, borrow = decode(loop.a)
        traces = [next(raw) for _ in range(loop.m)]
        counts = tuple(map(_measure, traces))
        zero = int(traces[-1][3])
        high_trigger, hi, out = decode(loop.b)
        assert high_trigger == 1-zero
        assert next(raw) == str(out)+"1"
        result.append(Return(j*loop.period, trigger, lo, borrow, counts, zero, hi, out))
    return tuple(result)
