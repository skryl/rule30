"""Unencoded three-cell Rule 30 queries, a stationary feeder, and a physical receiver."""
from dataclasses import dataclass
from functools import lru_cache

from research.compass.four_signed.compass_four_signed import inverse
from research.general.recurrent.recurrent import _evolve
from research.general.recurrent_program.recurrent_program import CLOCK
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS, SEAL
from research.two.five_maps.two_five_maps import codes, compile_map

RECEIVER = (207442, 278445, 140453, 140453, 140453)
RING = 0x4A43CBE710B5BCB4841F4627477BE47839B9
# Mask -> (ticks, width, bits, shield cut). Triple index x0+2*x1+4*x2.
GATES = {
    0x00: (2, 3, 2, 2),
    0x01: (9, 12, 749, 9),
    0x10: (6, 7, 41, 6),
    0x11: (2, 3, 1, 2),
    0x44: (4, 5, 8, 4),
    0x45: (6, 8, 60, 5),
    0x46: (5, 6, 55, 5),
    0x47: (5, 6, 35, 4),
    0x54: (3, 4, 5, 2),
    0x55: (2, 4, 1, 2),
    0x56: (6, 8, 234, 5),
    0x57: (3, 4, 8, 2),
    0xa8: (2, 2, 2, 2),
    0xa9: (6, 8, 235, 5),
    0xaa: (2, 4, 0, 2),
    0xab: (3, 4, 4, 2),
    0xb8: (5, 6, 34, 4),
    0xb9: (6, 8, 220, 5),
    0xba: (6, 8, 61, 5),
    0xbb: (5, 7, 35, 4),
    0xee: (2, 3, 6, 2),
    0xef: (7, 9, 167, 6),
    0xfe: (9, 12, 3980, 8),
    0xff: (2, 3, 5, 2),
}


def legal(mask):
    """Exact class for arbitrary observations of the whole second row."""
    if mask not in range(256):
        return False
    a = [(mask >> i) & 1 for i in range(8)]
    return a[2] == a[6] and a[3] == a[5] == a[7] and a[1] in (a[2], a[3])


def series(data, n):
    """First triple on each stationary strobe, with site 0 in the low bit."""
    for _ in range(n):
        yield data & 7
        data = _evolve((data << 11) | 681, 11)
    yield data & 7


def profile(data):
    """Unbounded stationary reference orbit. High input bits default to zero."""
    return Row(f"{42:07b}"[::-1]+f"{data:b}"[::-1], -7, f"{RING:0143b}")


@dataclass(frozen=True)
class Program:
    tape: str
    turns: int
    cycles: int
    width: int
    ticks: int
    rounds: int
    device: int

    @property
    def data_site(self):
        return len(self.tape)-66*self.turns

    @property
    def contact(self):
        return 11*self.cycles+self.ticks

    def board(self, data, right="0"):
        if not isinstance(data, int) or data < 0:
            raise ValueError("expected nonnegative packed data")
        return Row(self.tape+f"{data:b}"[::-1], -66*self.turns, "10", right)


def _inverse(commands, turns):
    # Keep the high end in increasing site order, using an arbitrary blank
    # scratch tail. Every command shields the tape compiled to its left.
    high = width = 0
    for ticks, size, bits in commands:
        high = _evolve((high << size) | bits, ticks)
        width += size
    stripe = ("1" if turns % 2 else "") + "01" * (53*turns//2)
    target = stripe+f"{high:0{width}b}"[::-1]
    return inverse(13*turns, target)


def _clear(tape, turns, span):
    # Check the negative detector strip without using any input bits.
    elapsed = 13*span
    if len(tape)-66*turns < elapsed:
        return False
    z = int(tape[::-1], 2) >> (66*turns-64-elapsed)
    for j in range(elapsed, -1, -1):
        if (z >> j) & ((1 << 64)-1) == 0xAAAAAAAAAAAAAAAA:
            return False
        z ^= (z >> 1) | (z >> 2)
    return True


@lru_cache(maxsize=32)
def _program(n, mask, device):
    if not isinstance(n, int) or n < 0:
        raise ValueError("expected nonnegative cycle count")
    if mask is None:
        t = w = 0
        gate = ()
    else:
        if mask not in GATES:
            raise ValueError("function fails the robust three-cell criterion")
        t, w, q, _ = GATES[mask]
        gate = ((t, w, q),)
    elapsed = 11*n+t
    chunks = (elapsed+12)//13
    slack = 13*chunks-elapsed
    rounds = chunks+len(RECEIVER)
    span = rounds+len(device)+len(SEAL)+41
    lead = ((11, 11, 681),)*n+gate+((1, 2, 0),)*slack
    tail = tuple((13, 19, q) for q in RECEIVER+device+SEAL)
    origin = -6*chunks+slack-t+w
    delay = 8*((7*span-origin+47)//48)
    while True:
        turns = span+delay
        tape = _inverse(lead+tail+((13, 19, CLOCK),)*(41+delay), turns)
        if _clear(tape, turns, span):
            return Program(tape, turns, n, w, t, rounds, len(device))
        if delay >= 2048*span:
            raise AssertionError("uniform guard failed")
        delay = min(2*delay, 2048*span)


def program(n=0, mask=None, maps=()):
    """Compile the controller from a cycle count, optional gate and finite maps.

    No data bits or anticipated gate outputs enter this computation. Without
    a gate, the raw site itself feeds the receiver. The alarm tests state 0.
    """
    return _program(n, mask, tuple(q for f in maps for q in codes(compile_map(f))))


@dataclass(frozen=True)
class Trace:
    triples: tuple[int, ...]
    bit: int
    states: tuple[int, ...]
    hits: tuple[int, ...]
    date: int


def replay(p, data, *, edit=False, right="0"):
    """Run one uninterrupted physical cone. Optionally toggle only the gate output."""
    row = p.board(data, right)
    date = 13*p.turns+4
    end = date+23
    lo, hi = -64-end, 72+end
    raw = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    triples, states, hits = [], [], []
    for t in range(end+1):
        if t <= 11*p.cycles and t % 11 == 0:
            triples.append((raw >> (p.data_site-lo-t)) & 7)
        if t == p.contact:
            j = p.data_site+p.ticks-p.width-lo-t
            bit = (raw >> j) & 1
            if edit:
                raw ^= 1 << j
        if 13*p.rounds <= t <= 13*(p.rounds+p.device) and (t-13*p.rounds) % 130 == 0:
            j = 6*(p.turns-t//13)-lo-t
            states.append(PACKETS.index((raw >> j) & 255))
        if (raw >> (-64-lo-t)) & ((1 << 137)-1) == DETECTOR:
            hits.append(t)
        raw ^= (raw >> 1) | (raw >> 2)
    return Trace(tuple(triples), bit, tuple(states), tuple(hits), date)
