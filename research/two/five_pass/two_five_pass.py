"""Stationary five-way classification of a fresh arbitrary-width debit."""

from dataclasses import dataclass
from functools import lru_cache

from research.double_relay.guard.double_relay_guard import _dense, _drive
from research.double_tape.overview.double_tape import _natural
from research.double_tape.socket_add.double_tape_socket_add import HANDOFF, LOW
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_rearm.two_five_rearm import Command, compile_program
from research.watch_head.fork.watch_head_fork import undo

READER = (135577, 140453, 140453)
WORDS = (290, 511, 370, 434, 298, 502, 382, 442)
RESULT = (4, 1, 0, 4, 2, 0, 3, 2)
LEADING = (1, 3, 2, 3, 0)
OVERRIDE = (3, 0, 5, 7, 2)


@dataclass(frozen=True)
class Pass:
    """Low k+1 ordinary digits, one zero spacer and the leading digit."""

    k: int
    lo: int
    hi: int
    mask: int = 16
    count: int = 0

    def __post_init__(self):
        _natural(self.k, self.lo, self.hi, self.mask, self.count)
        if self.lo >= self.span or self.hi >= 4 or self.mask >= 32:
            raise ValueError("expected k+1 low digits, one high digit and a five-bit mask")

    @property
    def span(self):
        return 4**(self.k+1)

    @property
    def ordinary(self):
        return self.lo+self.hi*self.span

    @classmethod
    def of_nat(cls, n, mask=16, count=0):
        _natural(n)
        k = max(0, (n.bit_length()-1)//2-1)
        hi, lo = divmod(n, 4**(k+1))
        return cls(k, lo, hi, mask, count)

    @property
    def tuned(self):
        return max(self.count, (8*self.k-461+12927)//12928)

    @property
    def debit(self):
        return Command(self.tuned, self.k+2, self.lo+4*self.hi*self.span)

    @property
    def pad(self):
        return 461+12928*self.tuned-8*self.k

    @property
    def period(self):
        return 6621+142208*self.tuned

    def load(self, target="", backend="auto"):
        """All five packet inputs share this lower tape."""
        data = _dense(READER, target, backend)
        data = compile_program((self.debit,), data, backend)
        if self.pad:
            data = undo(self.pad, data, "0", backend)+"0"*(2*self.pad)
        result = _drive(self.mask, data, backend)
        assert len(result) == len(target)+self.period
        return result


@lru_cache(maxsize=16)
def _program(program, backend):
    data = ""
    for p in reversed(program):
        data = p.load(data, backend)
    return data


def tape(program, backend="auto"):
    """Exact finite suffix of the corresponding stream."""
    return _program(tuple(program), backend)


def input_row(program, state=0, *, right="0", backend="auto"):
    _natural(state)
    if state >= 5:
        raise ValueError("expected a packet index below five")
    data = tape(program, backend)
    return Row(data+f"{PACKETS[state]:08b}"[::-1], -len(data), right=right)


@dataclass(frozen=True)
class Return:
    tick: int
    state: int
    issued: int
    trigger: int
    opened: int
    closed: int
    raw: int
    next_state: int


def _patch(row, windows, tick, literal):
    """Set three consecutive sites after measuring the unmodified debit."""
    lo = min(j-t for t, j, _ in windows)
    stop = max(j+t+w for t, j, w in windows)
    x = packed(cone(row, lo, stop))
    now = 0
    edited = False
    for t, j, w in windows:
        if not edited and t > tick:
            x = evolve(x, tick-now)
            pos = 19-tick-lo
            x = (x & ~(7 << pos)) | (literal << pos)
            now, edited = tick, True
        x = evolve(x, t-now)
        now = t
        yield f"{(x >> (j-t-lo)) & ((1 << w)-1):0{w}b}"[::-1]


def replay(program, state=0, *, right="0", edit=None, literal=None, backend="auto"):
    """Measure every debit and packet on one exact cone.

    edit chooses a zero-based pass, toggling its just-written low bit
    at site 24. With literal provided, replace sites 19..21 instead.
    Every raw measurement on the edited tick precedes the change.
    """
    program = tuple(program)
    if edit is not None:
        _natural(edit)
        if edit >= len(program) or program[edit].hi != 1:
            raise ValueError("choose an existing pass with leading digit one")
    if literal is not None:
        _natural(literal)
        if edit is None or literal >= 8:
            raise ValueError("specify a pass for the three-bit literal")
    row = input_row(program, state, right=right, backend=backend)
    if not program:
        return ()
    windows = []
    tick, flip = 0, None
    for j, p in enumerate(program):
        d = p.debit
        t = tick+132+p.pad
        base = -58-p.pad-d.pin+d.opening
        windows.extend(((tick, 0, 8), (tick+132, -58, 2), (t, -58-p.pad, 2),
                        (t+d.opening, base+182, 2),
                        (t+d.opening+5911, base+5911+200, 1),
                        (t+d.opening+5922, base+5922+182, 2)))
        for i in range(1, d.k+1):
            u, site = t+d.opening+HANDOFF+8*i, base+HANDOFF+LOW-8*i
            windows.extend(((u-8, site-8, 7), (u, site, 7)))
        tick += p.period
        assert (u, site) == (tick-39, 18)
        windows.extend(((tick-39, 18, 9), (tick, 0, 8)))
        if j == edit:
            flip = (tick-39, 24)
    if literal is None:
        words = iter(sample(row, windows, backend, flip=flip)[1])
    else:
        words = _patch(row, windows, flip[0], literal)

    def digit(word):
        return int(word[6])+2*int(word[3])

    result, tick = [], 0
    for p in program:
        before = PACKETS.index(packed(next(words)))
        issued, guard = next(words)
        assert guard == "1" and next(words) == issued+"1"
        opened = 3-int(next(words), 2)
        trigger = int(next(words))
        closed = 3-int(next(words), 2)
        for i in range(1, p.debit.k+1):
            opened += digit(next(words))*4**i
            closed += digit(next(words))*4**i
        raw = packed(next(words))
        after = PACKETS.index(packed(next(words)))
        tick += p.period
        result.append(Return(tick, before, int(issued), trigger, opened, closed, raw, after))
    return tuple(result)


if __name__ == "__main__":
    sequence = (Pass(0, 0, 1), Pass(57, 0, 1))*2
    for r in replay(sequence, edit=1):
        print(r)
