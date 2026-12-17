"""A stationary two-source decision, arithmetic operation and feedback.

The same fixed packet program runs on every return, using the prior
borrow and the physical first-halt coincidence. Initial operands
are resupplied, and the incoming borrow is live.
"""

from dataclasses import dataclass
from functools import lru_cache

from research.double_relay.guard.double_relay_guard import RECEIVER, _bits, _evolve
from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.socket_add.double_tape_socket_add import HANDOFF, LOW
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS, SLOTS
from research.two.five_maps.two_five_maps import codes, compile_map
from research.two.five_rearm.two_five_rearm import Command, compile_program, launch
from research.two.five_velocity.two_five_velocity import Loop, _load, _measure, _velocity, _windows
from research.two_reach.race.two_reach_race import EQUALITY, schedule
from research.watch_head.fork.watch_head_fork import undo

XOR = 6


def circuit(x, y, h, mask):
    """Truth table in order 00, 01, 10, 11 with low bit first."""
    if not isinstance(mask, int) or not 0 <= mask < 16:
        raise ValueError("expected a four-bit decision table")
    word, _ = schedule(x, y, h, EQUALITY)
    turns = tuple(a for b in word for a in SLOTS[b])
    table = tuple(0 if mask >> (2*int(i >= 2) + i % 2) & 1 else 2 for i in range(5))
    return RECEIVER+SLOTS[1]+turns+tuple(codes(compile_map(table)))


@lru_cache(maxsize=8)
def _right(commands):
    # A temporary blank upper side produces the prescribed 19 cells
    # per turn, leaving the lower target arbitrary.
    high = 0
    for op in commands:
        high = _evolve((high << 19) | op, 13)
    return _bits(high, 19*len(commands))


def preload(commands, target, backend="auto"):
    """The packet-to-subtraction port consumes two extra zero cells."""
    boundary = undo(3, target, "021", backend) if target else ""
    return undo(13*len(commands), boundary+"00"+_right(commands), "0", backend)


@dataclass(frozen=True)
class Machine:
    commands: tuple
    loop: Loop

    def __post_init__(self):
        if self.pad < 0:
            raise ValueError("not enough padding for a stationary return")

    @property
    def turns(self):
        return len(self.commands)

    @property
    def date(self):
        return 13*self.turns

    @property
    def site(self):
        return 2-6*self.turns

    @property
    def pad(self):
        return self.loop.pad+1-6*self.turns

    @property
    def period(self):
        return self.loop.period+7*self.turns+4


def build(x, y, horizon, mask=XOR, *, a=0, b=0, length=1, n=0):
    """Choose the minimal digit widths and shortest second countdown.

    Python length is the positive number of growth observations.
    The Lean argument m in Decision.build equals length minus one.
    """
    _natural(a, b, length, n)
    commands = circuit(x, y, horizon, mask)
    k, l = (max(0, j.bit_length()-1)//2 for j in (a, b))
    v = max(0, 8*(k+l)+120*length+6*len(commands)-1045-12928*n+12927)//12928
    loop = Loop(Command(n, k, a), Command(v, l, b), length)
    return Machine(commands, loop)


@lru_cache(maxsize=8)
def program(w, rounds, backend="auto"):
    """Finite suffix of the stationary input, independent of the starting bit."""
    _natural(rounds)
    tape = ""
    for _ in range(rounds):
        if tape and w.pad:
            tape = undo(w.pad, tape, "0", backend)
        tape += "0"*(2*w.pad)
        tape = compile_program([w.loop.b], tape, backend)
        tape = _velocity(w.loop.m, tape, backend)
        tape = compile_program([w.loop.a], tape, backend)
        tape = preload(w.commands, tape, backend)
    assert len(tape) == w.period*rounds
    return tape


@dataclass(frozen=True)
class Round:
    incoming: int
    coincidence: int
    gate: int
    request: int
    low: int
    borrow: int
    counts: tuple[int, ...]
    zero: int
    high: int
    outgoing: int


def replay(w, q, rounds, *, flip=None, backend="auto", right="0"):
    """Sample every gate, written magnitude, marker and borrow from one cone.

    Optional flip is a round index. The physical gate is sampled and then
    toggled at just that site. The request is the amount actually used.
    """
    row = launch(program(w, rounds, backend), q, right)
    if flip is not None:
        _natural(flip)
        if flip >= rounds:
            raise ValueError("flip must precede the last return")
        flip = (w.period*flip+w.date, w.site)
    probes = []

    def command(d, tick, site):
        base = site-d.pin+d.opening
        probes.append((tick+5911+d.opening, base+5911+200, 1))
        probes.append((tick+5922+d.opening, base+5922+182, 2))
        for i in range(1, d.k+1):
            probes.append((tick+d.opening+HANDOFF+8*i, base+HANDOFF+LOW-8*i, 7))
        probes.append((tick+d.ticks, site+d.ticks-d.cells, 2))

    a, b, m = w.loop.a, w.loop.b, w.loop.m
    for k in range(rounds):
        t0 = k*w.period
        probes.append((t0, 0, 2))
        probes.append((t0+13*8, -6*8, 8))
        probes.append((t0+13*(w.turns-10), -6*(w.turns-10), 8))
        probes.append((t0+w.date, w.site, 1))
        t, s = t0+w.date+3, w.site-1
        probes.append((t, s, 2))
        command(a, t, s)
        t, s = t+a.ticks, s+a.ticks-a.cells
        probes.extend(_windows(t, s, m))
        command(b, t+82+820*m, s-62-120*m)
        probes.append((t0+w.period, 0, 2))
    if not probes:
        return ()
    _, words = sample(row, probes, backend, flip=flip)
    raw = iter(words)

    def read_command(d):
        trigger = int(next(raw))
        value = 3-int(next(raw), 2)
        for i in range(1, d.k+1):
            digit = next(raw)
            value += (int(digit[6])+2*int(digit[3]))*4**i
        bit, guard = next(raw)
        assert guard == "1"
        return trigger, value, int(bit)

    results = []
    for _ in range(rounds):
        incoming, guard = map(int, next(raw))
        assert guard == 1
        assert packed(next(raw)) == PACKETS[2*incoming]
        packet = next(raw)
        coincidence = int(packet[5])
        assert packed(packet) == PACKETS[2*incoming+coincidence]
        gate = int(next(raw))
        loaded = next(raw)
        request, low, borrow = read_command(a)
        assert loaded == str(1-request)+"1"
        traces = [next(raw) for _ in range(m)]
        counts = tuple(map(_measure, traces))
        zero = int(traces[-1][3])
        trigger, high, out = read_command(b)
        assert trigger == 1-zero
        assert next(raw) == str(out)+"1"
        results.append(Round(incoming, coincidence, gate, request, low, borrow,
                             counts, zero, high, out))
    return tuple(results)


def span(w):
    """Number of nonpositive rays required before perpetual growth."""
    width = 19*w.turns+2+w.loop.a.cells+143
    ticks = w.date+3+w.loop.a.ticks+78
    return width+101*((35*ticks+113)//101)-11*ticks


@lru_cache(maxsize=4)
def _growth_prefix(w, backend):
    # Same 101-periodic left background for every circuit and operand.
    width = 19*w.turns+2+w.loop.a.cells+143
    depth = span(w)-width-13
    stock = _load(_stock(-depth-13, depth), backend)
    tape = preload(w.commands, compile_program([w.loop.a], stock, backend), backend)
    assert len(tape) == span(w)
    return tape


def growing(w, q, backend="auto"):
    """A finite input for all positive observations. Only the first operand is used."""
    r = launch(_growth_prefix(w, backend), q)
    return Row(r.data, r.start, _stock(-101, 101)[::-1])


def growth(w, q, observations, *, flip=False, backend="auto"):
    """Read the actual front location after the first subtraction."""
    _natural(observations)
    if not observations:
        return ()
    x = growing(w, q, backend)
    a = w.loop.a
    windows = _windows(w.date+3+a.ticks, w.site-1+a.ticks-a.cells, observations)
    _, raw = sample(x, windows, backend, flip=(w.date, w.site) if flip else None)
    return tuple(map(_measure, raw))
