"""Two unary command marks and a single live mode bit in Rule 30."""
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import compact
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS, SEAL, SLOTS
from research.two.five_maps.two_five_maps import codes, compile_map
from research.two_reach.dwell.two_reach_dwell import patch
from research.two_reach.first.two_reach_first import dense
from research.two_reach.register.two_reach_register import ENCODE


TABLE = (I("decX", 1, 2), I("decY", 0, 8), I("decY", 9, 9), I("decX", 4, 5),
         I("decY", 3, 6), I("decY", 7, 8), I("decX", 10, 11), I("decX", 5, 5),
         I("halt"), I("decX", 9, 9), I("decY", 6, 6), I("decY", 9, 9))
HEADER = (0, 1)
BRACKET = (1, 0, 0, 0, 0)+HEADER
BEGIN = (0, 4, 1, 3, 2)
END = (4, 1, 3, 2, 0)


def _check(x, y, mode):
    if min(x, y) < 0 or mode not in (0, 1):
        raise ValueError("expected natural operands and one mode bit")


def moves(x, y, n, cycle=False):
    """Width n is a count of groups. Larger markers remain unread."""
    if min(x, y, n) < 0:
        raise ValueError("negative operand or width")
    a, b = (5*x, 5*y+2) if cycle else (5*x+2, 5*y+3)
    return tuple(int(i == a or i == b) for i in range(5*n+(0 if cycle else 2)))


def commands(x, y):
    """All nonconstant control information in the horizon-free dense input."""
    if min(x, y) < 0:
        raise ValueError("negative operand")
    return tuple(int(j in (1, 5*x+4, 5*y+5)) for j in range(5*max(x, y)+6))


@lru_cache(maxsize=8)
def install(x, y, mode=False):
    """The exact two-sided periodic-exterior input. No sampling end date is needed."""
    _check(x, y, mode)
    r = patch(commands(x, y))
    return Row(r.data[:-8]+f"{PACKETS[3+mode]:08b}"[::-1], r.start, r.left, r.right)


@dataclass(frozen=True)
class Trace:
    commands: tuple
    packets: tuple

    def flags(self, j):
        z = PACKETS[self.packets[j]]
        return bool((z >> 7) & 1), bool((z >> 4) & 1)

    def decode(self, j, w):
        """Decode one active pair through the selected exit from current and future data."""
        if min(j, w) < 0 or j+5*w > len(self.commands):
            raise ValueError("need a complete scan")
        x = next((i for i in range(w) if self.commands[j+5*i]), None)
        y = next((i for i in range(w) if self.commands[j+5*i+1]), None)
        done, accept = self.flags(j)
        if done:
            q = 8 if accept else 9
        elif PACKETS[self.packets[j]] & 4:
            q = 3
        else:
            q = 7 if x is None else 6 if y is None else 0
        return State(q, x or 0, y or 0)


def raw(row, n, backend="auto", flip=None):
    """Read the actual marker and eight packet cells on all command visits."""
    _, t = sample(row, ((39*j, -18*j-1, 9) for j in range(n+1)), backend, flip=flip)
    return Trace(tuple(int(s[0]) for s in t), tuple(PACKETS.index(int(s[1:][::-1], 2)) for s in t))


@dataclass(frozen=True)
class Job:
    x: int
    y: int
    width: int

    def __post_init__(self):
        if min(self.x, self.y) < 0 or max(self.x, self.y) >= self.width:
            raise ValueError("both operands must be smaller than the width")


def series(jobs, mode=False, *, edit=None, backend="auto"):
    """Realize the requested prefix of the open input stream. No mode enters its commands."""
    jobs = tuple(jobs)
    if mode not in (0, 1) or (edit is not None and edit not in range(len(jobs))):
        raise ValueError("invalid mode or edit point")
    starts = []
    word = list(HEADER)
    for job in jobs:
        starts.append(len(word))
        word.extend(moves(job.x, job.y, job.width))
        word.extend(BRACKET)
    flip = None
    if edit is not None:
        p = starts[edit]-2
        flip = (39*p, 7-18*p)
    r = raw(dense(word, 3+mode), len(word), backend, flip)
    if tuple(word) != r.commands[:-1]:
        raise AssertionError("changed a command")
    return tuple(starts), r


def carry(job, r, backend="auto"):
    """Act on two stored bits without resetting the carrier."""
    if r not in range(4):
        raise ValueError("expected a two-bit register")
    word = moves(job.x, job.y, job.width)
    t = raw(dense(word, ENCODE[r]), len(word), backend)
    return ENCODE.index(t.packets[-1])


def rotation(job, s, backend="auto"):
    """A conditional five-cycle with independent markers at offsets 0 and 2."""
    if s not in range(5):
        raise ValueError("expected a five-state packet")
    from research.two_feedback.overview.two_feedback_compile import fast
    word = moves(job.x, job.y, job.width, True)
    body = tuple(v for b in word for v in SLOTS[b])
    turns = tuple(codes(compile_map(BEGIN)))+body+tuple(codes(compile_map(END)))
    n = len(turns)
    tape = fast(turns, 0, 1, backend)[-19*n:]
    row = Row(tape+f"{PACKETS[s]:08b}"[::-1], -len(tape))
    _, result = sample(row, [(13*n, -6*n, 8)], backend)
    return PACKETS.index(int(result[0][::-1], 2))


class Pulse(NamedTuple):
    date: int
    hits: tuple


def alarm(x, y, mode, n, *, flip=False, backend="auto"):
    """Replay a checked compact guard through 23 ticks after the alarm date."""
    _check(x, y, mode)
    word = HEADER+moves(x, y, n)
    tape = tuple(v for b in word for v in SLOTS[b])+tuple(codes((1, 5)))+SEAL+(280326,)*41
    d = 8*((7*len(tape)+47)//48)
    while True:
        bits = compact(tape, d, 1, backend)
        if bits is not None:
            break
        if d == 2048*len(tape):
            raise AssertionError("guard failed")
        d = min(2*d, 2048*len(tape))
    turns = len(tape)+d
    row = Row(bits+f"{PACKETS[3+mode]:08b}"[::-1], -66*turns, "10")
    date = 13*turns+4
    end = date+23
    lo, hi = -64-end, 72+end
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    if flip:
        z ^= 1 << (6*turns+7-lo)
    hits = []
    for tick in range(end+1):
        if (z >> (-64-lo-tick)) & ((1 << 137)-1) == DETECTOR:
            hits.append(tick)
        z ^= (z >> 1) | (z >> 2)
    return Pulse(date, tuple(hits))
