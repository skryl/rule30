"""Selective reporting with one fixed period-101 exterior and a blank tail."""

from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import stock
from research.double_tape.overview.double_tape import _natural
from research.double_tape.three.double_tape_three import CODE, PERIOD, INITIAL, tape as key_tape
from research.double_tape.three_borrow.double_tape_three_borrow import _key
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.watch_head.fork.watch_head_fork import undo

WEST = "".join(str(stock(-45-i)) for i in range(101))


def duration(p):
    return PERIOD if p in (0, 1, 2) else p.period


def guard(m, report):
    return (1,)+(0,)*(3*m)+((0, 1, 0) if report else (1, 1, 1))


def closing(m):
    return (1,)+(0,)*(3*m+1)


def cut(t):
    return 10*t-101*((t+304)//5)-44


@lru_cache(maxsize=6)
def detector(m, backend="auto"):
    return key_tape(closing(m), backend)+"01"


def _append(p, target, backend):
    return _key(target, p, 0, backend) if p in (0, 1, 2) else p.load(target, backend)


def _terminal(size):
    """Finish.last, on the last 'size' sites below the station."""
    if size < 26:
        raise ValueError("terminal stock too short")
    n = size-26
    stripe = "".join(str(stock(-2-size+i)) for i in range(101))
    return (stripe*((n+100)//101))[:n] + f"{CODE[1]:026b}"[::-1]


def _expand(inner, size, backend):
    """Pull the terminal stock through the entire compact script in one pass.

    At each tick, two bits on the moving seam determine the predecessor
    immediately west of that seam. Any valid trit seed gives the same
    inverse on this side. Use the trit-2 seed to obtain the seam.
    """
    t = len(inner)
    x = int(inner[::-1], 2) | (INITIAL[2] << t)
    edge = bytearray(t)
    for i in range(t):
        edge[i] = 48+(x & 3)
        x ^= x >> 1 | x >> 2
    return undo(t, _terminal(size), edge.decode(), backend)+inner


@lru_cache(maxsize=6)
def _tape(program, marks, m, backend, full):
    if any(1211+duration(p) > 1212*m for p in program):
        raise ValueError("guard too short")
    lower = key_tape(closing(m), backend)
    for i in reversed(range(len(program))):
        lower = _append(program[i], lower, backend)
        for k in reversed(guard(m, i in marks)):
            lower = _key(lower, k, 0, backend)
    if full:
        return _expand(lower, -cut(len(lower))-2-len(lower), backend)
    return lower


@dataclass(frozen=True)
class Patch:
    row: Row
    ticks: tuple[int, ...]
    m: int
    full: bool

    @property
    def terminal(self):
        return self.ticks[-1]+PERIOD*(3*self.m+2)

    def hits(self, through=None, *, flip=None, backend="auto"):
        """Test the whole detector at all ticks. A flip precedes its tick's test."""
        if through is None:
            through = self.terminal+404 if self.full else self.ticks[-1]
        _natural(through)
        if not self.full and through > self.ticks[-1]:
            raise ValueError("compact tape certifies only the reporting interval")
        word = detector(self.m, backend)
        target = int(word[::-1], 2)
        mask = (1 << len(word))-1
        data = int(cone(self.row, -len(word)-through, through)[::-1], 2)
        out = []
        for t in range(through+1):
            if flip is not None and flip[0] == t:
                j = through-t+len(word)+flip[1]
                if j >= 0:
                    data ^= 1 << j
            if data >> (through-t) & mask == target:
                out.append(t)
            data ^= data >> 1 | data >> 2
        return out


def patch(program, state, *, marks=(), m=6, full=True, backend="auto"):
    """Build a common lower tape. The final boundary always reports.

    With full=False this returns only the exact causal window through
    that boundary. Full mode also installs the last command and stock.
    """
    _natural(m)
    program, marks = tuple(program), frozenset(marks)
    if state not in (0, 1, 2):
        raise ValueError("expected a trit")
    _natural(*marks)
    if any(j > len(program) for j in marks):
        raise ValueError("report outside the program")
    lower = _tape(program, marks, m, backend, full)
    dates = [0]
    for p in program:
        dates.append(dates[-1]+duration(p)+PERIOD*(3*m+4))
    data = lower+f"{INITIAL[state]:024b}"[::-1]
    row = Row(data, -2-len(lower), WEST if full else "0", "0")
    result = Patch(row, tuple(dates), m, full)
    if row.start != (cut(result.terminal) if full else -2-result.terminal):
        raise AssertionError("unexpected stock cut")
    return result
