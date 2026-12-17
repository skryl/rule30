"""Geometric zero wire feeding a signed increment and a fixed Rule 30 detector."""
from dataclasses import dataclass
from functools import lru_cache

from research.double_tape.geometric.double_tape_geometric import ENDPOINT, RIGHT_UNIT, PERIOD, initial17, stock58
from research.general.orbits.orbits import cone
from research.general.recurrent_program.recurrent_program import CLOCK
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS, SEAL
from research.two.five_maps.two_five_maps import codes, compile_map
from research.two.five_receiver.two_five_receiver import RECEIVER, _clear, _inverse


def source():
    """Unmarked stock at and above ray 184, with signed operand one."""
    return Row(f"{initial17(1, 1):017b}"[::-1], 184, right=stock58(201, 101))


@dataclass(frozen=True)
class Program:
    index: int
    tape: str
    turns: int
    rounds: int
    device: int

    @property
    def ray(self):
        """Physical initial coordinate of the first operand site."""
        return len(self.tape)-66*self.turns

    @property
    def test(self):
        return self.index*PERIOD+5911

    @property
    def date(self):
        return 13*self.turns+4

    @property
    def wire(self):
        return self.ray+16+self.test

    def mark(self, n):
        return self.ray+ENDPOINT+RIGHT_UNIT*n-184

    def board(self, n):
        """Only the location of a single cleared stock cell depends on n."""
        if not isinstance(n, int) or n < 0:
            raise ValueError("expected a nonnegative count")
        end = ENDPOINT+RIGHT_UNIT*n
        x = source()
        assert x[end] == 1
        return Row(self.tape+cone(x, 184, end)+"0", -66*self.turns, "10", stock58(end+1, 101))


def _prepare(x, floor, t, device):
    """Compile the terminal device for a ray measurement at a known tick."""
    chunks = (t+12)//13
    slack = 13*chunks-t
    rounds = chunks+len(RECEIVER)
    span = rounds+len(device)+len(SEAL)+41
    # The known cone occupies 2*t sites, giving a zero-reach first
    # command. Extract the left inverse only. No mark is present here.
    known = cone(x, floor, floor+2*t)
    lead = ((t, 2*t, int(known[::-1], 2)),)+((1, 2, 0),)*slack
    tail = tuple((13, 19, q) for q in RECEIVER+device+SEAL)
    origin = -6*chunks+slack-t
    delay = 8*((7*span-origin+47)//48)
    while True:
        turns = span+delay
        tape = _inverse(lead+tail+((13, 19, CLOCK),)*(41+delay), turns)
        if not tape.endswith(known):
            raise AssertionError("inverse changed the right input")
        tape = tape[:-2*t]
        if _clear(tape, turns, span):
            return tape, turns, rounds
        if delay >= 2048*span:
            raise AssertionError("uniform guard failed")
        delay = min(2*delay, 2048*span)


@lru_cache(maxsize=4)
def _compile(index, device):
    if not isinstance(index, int) or index < 0:
        raise ValueError("expected a nonnegative instruction index")
    t = PERIOD*index+5919
    return Program(index, *_prepare(source(), 184, t, device), len(device))


def program(index=0, maps=()):
    """Use an independent fixed prefix for all geometric inputs n >= index."""
    return _compile(index, tuple(q for f in maps for q in codes(compile_map(f))))


@dataclass(frozen=True)
class Trace:
    wire: int
    received: int
    opened: int
    closed: int
    states: tuple[int, ...]
    hits: tuple[int, ...]
    date: int


def replay(p, n, *, edit=False):
    """Run an uninterrupted physical cone, optionally toggling exactly the zero wire."""
    x = p.board(n)
    if n < p.index:
        raise ValueError("the requested command must precede or coincide with zero")
    end = p.date+23
    lo, hi = -64-end, max(72+end, p.ray+2*(p.test+11)+1)
    z = int(cone(x, lo, hi+1)[::-1], 2)
    states, hits = [], []
    for t in range(end+1):
        if t == PERIOD*p.index+24 or t == p.test+11:
            a = (z >> (p.ray-lo)) & 3
            value = (a >> 1)+2*(a & 1)
            if t < p.test:
                old = value
            else:
                new = value
        if t == p.test:
            j = p.wire-lo-t
            wire = (z >> j) & 1
            if edit:
                z ^= 1 << j
        if t == p.test+8:
            received = (z >> (p.ray-lo)) & 1
        if 13*p.rounds <= t <= 13*(p.rounds+p.device) and (t-13*p.rounds) % 130 == 0:
            j = 6*(p.turns-t//13)-lo-t
            states.append(PACKETS.index((z >> j) & 255))
        if z >> (-64-lo-t) & ((1 << 137)-1) == DETECTOR:
            hits.append(t)
        z ^= z >> 1 | z >> 2
    return Trace(wire, received, old, new, tuple(states), tuple(hits), p.date)
