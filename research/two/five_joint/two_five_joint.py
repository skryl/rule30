"""Conditional base-four subtraction feeding a stationary Rule 30 alarm."""

from dataclasses import dataclass
from functools import lru_cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.geometric.double_tape_geometric import ENDPOINT, RIGHT_UNIT
from research.double_tape.socket_add.double_tape_socket_add import HANDOFF, LOW, install, scale
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS
from research.two.five_maps.two_five_maps import CODES
from research.two.five_zero.two_five_zero import _prepare

ACCEPT = CODES[4], CODES[1]
TEST = 5911


@dataclass(frozen=True)
class Program:
    a: int
    k: int
    stock: Row
    turns: int
    rounds: int

    @property
    def shift(self):
        """Translate the moving frame to physical sites j+tick+shift."""
        return self.stock.start+len(self.stock.data)-201

    @property
    def date(self):
        return 13*self.turns+4

    @property
    def wire(self):
        return self.shift+200+TEST

    def mark(self, n):
        _natural(n)
        return self.shift+ENDPOINT+RIGHT_UNIT*scale(self.k)*n

    def interval(self, n, lo, stop):
        """Exact input on [lo,stop), with space independent of the marker distance."""
        j = self.mark(n)
        bits = cone(self.stock, lo, stop)
        if lo <= j < stop:
            i = j-lo
            assert bits[i] == '1'
            return bits[:i]+'0'+bits[i+1:]
        return bits


@lru_cache(maxsize=4)
def program(a, k=None):
    """Specialize to A=a in k+1 base-four digits, for every geometric n."""
    _natural(a)
    if k is None:
        k = max(0, (a.bit_length()-1)//2)
    _natural(k)
    high = install(4**(k+1)-1-a, 0, k)
    t = HANDOFF+8*k
    tape, turns, rounds = _prepare(high.unmarked, high.floor, t, ACCEPT)
    data = tape+cone(high.unmarked, high.floor, 201)
    stock = Row(data, -66*turns, "10", high.unmarked.right)
    return Program(a, k, stock, turns, rounds)


@dataclass(frozen=True)
class Trace:
    wire: int
    signed: tuple[int, int]
    opened: int
    closed: int
    borrows: tuple[int, ...]
    states: tuple[int, int]
    hits: tuple[int, ...]
    date: int


def replay(p, n, *, edit=False):
    """Measure the first arithmetic command and alarm on one uninterrupted cone."""
    end = p.date+23
    lo, hi = -64-end, max(72+end, p.shift+2*(HANDOFF+8*p.k)+210)
    z = int(p.interval(n, lo, hi+1)[::-1], 2)
    offset = p.shift-lo

    def bit(j):
        return (z >> (offset+j)) & 1

    def pair(j):
        return 2*bit(j)+bit(j+1)

    def digit(j):
        return bit(j+6)+2*bit(j+3)

    hits, states, borrows = [], [], []
    opened = 3-pair(182)
    for t in range(end+1):
        if t == 24:
            initial = pair(184)
        if t == TEST:
            wire = bit(200)
            if edit:
                z ^= 1 << (offset+200)
        if t == TEST+11:
            final = pair(184)
            closed = 3-pair(182)
        if HANDOFF <= t <= HANDOFF+8*p.k and (t-HANDOFF) % 8 == 0:
            i = (t-HANDOFF)//8
            j = LOW-16*i
            borrows.append(bit(j))
            if i < p.k:
                opened += digit(j-16)*4**(i+1)
            if i > 0:
                closed += digit(j)*4**i
        if t in (13*p.rounds, 13*(p.rounds+len(ACCEPT))):
            j = 6*(p.turns-t//13)-lo-t
            states.append(PACKETS.index((z >> j) & 255))
        if z >> (-64-lo-t) & ((1 << 137)-1) == DETECTOR:
            hits.append(t)
        z ^= z >> 1 | z >> 2
    return Trace(wire, (initial, final), opened, closed,
                 tuple(borrows), tuple(states), tuple(hits), p.date)
