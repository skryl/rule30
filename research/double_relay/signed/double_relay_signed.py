"""Binary increment, hold and decrement on one common Rule 30 register."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.compass.four_signed.compass_four_signed import inverse
from research.general.orbits.orbits import cone
from research.general.recurrent_program.recurrent_program import CLOCK
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import DETECTOR, SEAL
from research.two.five_maps.two_five_maps import codes
from research.two.five_receiver.two_five_receiver import RECEIVER


MOVES = ("down", "stay", "up")
PACKETS = (22, 12, 44)
ROUTER = (169, 552, 19, 69, 1495, 339, 51, 360, 1043)
FINAL = RECEIVER + tuple(codes((4,))) + SEAL + (CLOCK,)*41


def _width(value, width, spare):
    if not isinstance(value, int) or value < 0:
        raise ValueError("expected a natural operand")
    minimum = (value+spare).bit_length()
    if width is None:
        return max(1, minimum)
    if not isinstance(width, int) or width < minimum:
        raise ValueError("operand and headroom do not fit the bank")
    return width


def digits(a, k):
    return tuple((5, 10, 182+512*(a >> i & 1)) for i in range(k))


def branch(zero, nonzero):
    return 7, 12, ROUTER[3*MOVES.index(zero)+MOVES.index(nonzero)]


def _step(x):
    return x ^ (x >> 1 | x >> 2)


def _compile(commands, stripe, backend):
    high = width = ticks = 0
    for t, w, value in commands:
        high = (high << w) | value
        width += w
        ticks += t
        for _ in range(t):
            high = _step(high)
    if not width:
        return ""
    return inverse(ticks, stripe+f"{high:0{width}b}"[::-1], backend)


def _clear(data, span, turns):
    t, j = 13*span, 6*turns
    if j < t:
        return False
    raw = int(data[66*turns-t-64:66*turns+t][::-1], 2)
    for i in range(t, -1, -1):
        if raw >> i & ((1 << 64)-1) == 0xAAAAAAAAAAAAAAAA:
            return False
        raw = _step(raw)
    return True


class Station(NamedTuple):
    row: Row
    site: int
    decision: tuple
    date: int


class Bank(NamedTuple):
    tick: int
    site: int
    mode: str
    opening: int
    raw: int
    carry: str

    @property
    def natural(self):
        if self.carry == "up":
            raise ValueError("increment overflow")
        return 0 if self.carry == "down" else self.raw


class Trace(NamedTuple):
    x: Bank
    test: int
    y: Bank
    hits: tuple
    date: int


@lru_cache(maxsize=24)
def _install(a, k, b, l, zero, nonzero, backend):
    lead = digits(a, k)+(branch(zero, nonzero),)+digits(b, l)+((2, 3, 6),)
    ticks = 5*(k+l)+9
    chunks = (ticks+12)//13
    lead += ((1, 2, 0),)*(13*chunks-ticks)
    span = chunks+len(FINAL)
    d = 8*((7*span+47)//48)
    while True:
        n = span+d
        commands = lead+tuple((13, 19, op) for op in FINAL+(CLOCK,)*d)
        stripe = ("1" if n % 2 else "")+"01"*(53*n//2)
        tape = _compile(commands, stripe, backend)
        if _clear(tape, span, n):
            break
        if d == 2048*span:
            raise AssertionError("uniform guard failed")
        d = min(2048*span, 2*d)
    site = len(tape)-66*n
    if site != 6*n+7*chunks-3:
        raise AssertionError("wrong board alignment")
    row = Row(tape+f"{PACKETS[0]:06b}"[::-1], -66*n, "10")
    return Station(row, site, (5*k, site-5*k+1), 13*n+4)


def install(a, b, *, k=None, l=None, zero="up", nonzero="down", backend="auto"):
    """Install both possible operations on Y without choosing the branch."""
    return _install(a, _width(a, k, 0), b, _width(b, l, 1), zero, nonzero, backend)


class _Run:
    def __init__(self, raw, index, origin, monitor=False):
        self.raw = raw
        self.j = index
        self.origin = origin
        self.t = 0
        self.monitor = monitor
        self.hits = []

    def evolve(self, ticks):
        for _ in range(ticks):
            if self.monitor and self.raw >> (-64-self.origin-self.t) & ((1 << 137)-1) == DETECTOR:
                self.hits.append(self.t)
            self.raw = _step(self.raw)
            self.t += 1

    def move(self):
        return PACKETS.index(self.raw >> self.j & 63)-1

    def bank(self, k, edit=None):
        begin = self.t
        site = self.origin+self.j+begin
        opening = closing = 0
        mode = carry = self.move()
        for i in range(k):
            if self.j < 10 or self.raw >> (self.j-10) & 511 != 182:
                raise AssertionError(("missing digit stem", i))
            if edit == i:
                self.raw ^= 1 << (self.j-1)
            d = self.raw >> (self.j-1) & 1
            opening |= d << i
            self.evolve(4)
            value = self.raw >> (self.j-1) & 1
            closing |= value << i
            self.evolve(1)
            self.j -= 10
            new = self.move()
            if d+carry != value+2*new:
                raise AssertionError(("bad carry", i))
            carry = new
        if opening+mode != closing+(carry << k):
            raise AssertionError("invalid bank balance")
        return Bank(begin, site, MOVES[mode+1], opening, closing, MOVES[carry+1])


def bank(a, k, move, *, edit=None, upper=0, backend="auto"):
    """Optional edit reverses one data cell at the chosen digit opening."""
    k = _width(a, k, 0)
    if edit is not None and (not isinstance(edit, int) or edit not in range(k)):
        raise ValueError("invalid digit")
    if not isinstance(upper, int) or upper < 0:
        raise ValueError("expected packed upper cells")
    data = _compile(digits(a, k), "", backend)
    j = len(data)
    raw = int(data[::-1] or "0", 2) | ((PACKETS[MOVES.index(move)]+(upper << 6)) << j)
    return _Run(raw, j, -j).bank(k, edit)


def replay(a, b, *, k=None, l=None, zero="up", nonzero="down", flip=False, backend="auto"):
    """Check one orbit including all the carrier states and stationary detector ticks."""
    k, l = _width(a, k, 0), _width(b, l, 1)
    row, site, decision, date = _install(a, k, b, l, zero, nonzero, backend)
    end = date+23
    lo = -64-end
    raw = int(cone(row, lo, end+73)[::-1], 2)
    run = _Run(raw, site-lo, lo, True)
    x = run.bank(k)
    if decision != (run.t, run.j+lo+run.t+1):
        raise AssertionError("decision alignment")
    if flip:
        run.raw ^= 1 << (run.j+1)
    test = run.raw >> (run.j+1) & 1
    if test != ((x.carry == "down") ^ bool(flip)):
        raise AssertionError("wrong branch")
    run.evolve(7)
    run.j -= 12
    y = run.bank(l)
    if x.opening != a or y.opening != b or y.mode != (zero if test else nonzero):
        raise AssertionError("invalid operand or selected operation")
    run.evolve(2)
    run.j -= 3
    if run.raw >> run.j & 1 != (y.carry == "down"):
        raise AssertionError("incorrect alarm request")
    run.evolve(end-run.t+1)
    return Trace(x, test, y, tuple(run.hits), date)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--k", type=int)
    parser.add_argument("--l", type=int)
    parser.add_argument("--zero", choices=MOVES, default="up")
    parser.add_argument("--nonzero", choices=MOVES, default="down")
    parser.add_argument("--flip", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        r = replay(**vars(args))
        print("X", r.x, "answer", r.test)
        print("Y", r.y)
        print("Detector date", r.date, "hits", r.hits)
    except ValueError as exc:
        parser.error(str(exc))
