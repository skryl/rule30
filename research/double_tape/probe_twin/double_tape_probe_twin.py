#!/usr/bin/env python3
"""Two geometric distances, live conditional writes and a fixed receiver."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay.guard.double_relay_guard import _bits
from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.probe_distance.double_tape_probe_distance import GAP, STEP, countdown
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS
from research.two.five_joint.two_five_joint import ACCEPT
from research.two.five_zero.two_five_zero import _prepare

PERIOD = 48*STEP
HALF = PERIOD//2
EAST = 48*GAP


def west(a, reserve=0):
    _natural(a, reserve)
    return -904966-2*PERIOD*a-reserve


def east(n):
    _natural(n)
    return 14+EAST*n


def head(m):
    """Layout at clock age 7+8m, including the three high taps."""
    _natural(m)
    u, v, w = m & 1, m >> 1 & 1, (m >> 1 ^ m >> 2) & 1
    return 32000+8*(1-u)+32*u+2*v+w


def register(a, n):
    """The minimum upper input. Material below -17 remains free."""
    _natural(a, n)
    x = countdown(0, 0)
    stock = _stock(-5, 101)*(EAST//101*n)
    data = _bits(head(6*a), 15)+x.data[:13]+stock+x.data[13:]
    return Row(data, -17, "0", x.right)


def load(a, n, *, reserve=0, program=""):
    """Place a western edge and an arbitrary finite command in the gap."""
    x = register(a, n)
    start = west(a, reserve)
    room = -18-start-len(program)
    if room < 0:
        raise ValueError("program exceeds western gap")
    return Row("1"+"0"*room+program+x.data, start, "0", x.right)


@dataclass(frozen=True)
class Visit:
    tick: int
    opening: tuple
    zero: bool
    written: tuple


def _windows(t, shift):
    return [(t, shift+t-17, 15), (t+11, shift+t+11, 1),
            (t+20, shift+t+3, 6), (t+21, shift+t+4, 1), (t+22, shift+t+6, 1)]


def _visit(words, t, m, terminal, force=False):
    start, wire, panel, top, mid = (next(words) for _ in range(5))
    if packed(start) != head(m) or int(wire) != terminal:
        raise AssertionError("wrong clock phase or zero sample")
    u, v, w = (int(start[i]) for i in (5, 1, 0))
    q = u ^ int(not (terminal or force))
    lower = w ^ ((1-u) & v)
    bridge = u | int(not (terminal or force))
    if packed(panel) != lower+2*v+4*bridge+8+48*q:
        raise AssertionError("wrong physical inputs at tick 20")
    written = q, int(mid), int(top)
    if written != (q, v ^ q, lower ^ (v | bridge)):
        raise AssertionError("wrong short write")
    return Visit(t, (u, v, w), bool(terminal), written)


def observe(x, a, n, backend="auto", *, shift=0, full=False, force=False):
    """Sample an uninterrupted full transfer or just the first live write."""
    _natural(a, n)
    if (full or force) and not n:
        raise ValueError("choose a positive distance for a full step or forced zero")
    if full and force:
        raise ValueError("forced zero only guarantees the short write")
    times = (0, HALF, PERIOD) if full else (0,)
    windows = [w for t in times for w in _windows(t, shift)]
    words = iter(sample(x, windows, backend, flip=(11, shift+11) if force else None)[1])
    result = tuple(_visit(words, t, 6*a+3*i, t == n*PERIOD, force)
                   for i, t in enumerate(times))
    for early, late in zip(result, result[1:]):
        if early.written != late.opening:
            raise AssertionError("the three actual writes did not return")
    return result


@dataclass(frozen=True)
class Receiver:
    a: int
    visit: int
    tape: str
    turns: int
    rounds: int

    @property
    def shift(self):
        return len(self.tape)-66*self.turns+17

    @property
    def contact(self):
        return PERIOD*self.visit+21

    @property
    def date(self):
        return 13*self.turns+4

    @property
    def marker(self):
        return self.shift+east(self.visit)

    def board(self, n, *, early=False, through=None):
        """Use a common left program. Optional clipping preserves both edges."""
        _natural(n)
        if n < self.visit or (early and n == self.visit):
            raise ValueError("visit must be reachable, strictly earlier for another marker")
        x = register(self.a, n)
        data = self.tape+x.data
        if early:
            k = self.marker+66*self.turns
            if data[k] != "1":
                raise AssertionError("expected unmodified stock")
            data = data[:k]+"0"+data[k+1:]
        row = Row(data, -66*self.turns, "10", x.right)
        if through is None:
            return row
        _natural(through)
        start = self.shift+west(self.a, max(0, self.shift)+through)
        return Row("1"+cone(row, start+1, row.start+len(data)), start, "0", row.right)


@lru_cache(maxsize=4)
def receiver(a, visit=0):
    """Select the observation visit before choosing the eastern distance."""
    _natural(a, visit)
    x = register(a, visit)
    return Receiver(a, visit, *_prepare(x, -17, PERIOD*visit+21, ACCEPT))


@dataclass(frozen=True)
class Report:
    opening: Visit
    states: tuple
    date: int
    hit: bool


def replay(p, n, backend="auto", *, early=False, trim=False):
    row = p.board(n, early=early, through=p.date if trim else None)
    t = p.contact-21
    windows = _windows(t, p.shift)
    windows += [(13*r, 6*(p.turns-r), 8) for r in (p.rounds, p.rounds+len(ACCEPT))]
    windows.append((p.date, -64, 137))
    order = sorted(windows)
    readings = dict(zip(order, sample(row, order, backend)[1]))
    words = iter(readings[w] for w in windows)
    visit = _visit(words, t, 6*(p.a+p.visit), early or n == p.visit)
    states = tuple(PACKETS.index(packed(next(words))) for _ in range(2))
    hit = packed(next(words)) == DETECTOR
    if states[0] != 4*visit.written[2] or (states[1] == 0) != hit or hit != bool(visit.written[2]):
        raise AssertionError("the written bit and stationary alarm disagree")
    return Report(visit, states, p.date, hit)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--station", action="store_true")
    parser.add_argument("--visit", type=int, default=0)
    args = parser.parse_args()
    print("edge", west(args.a), "marker", east(args.n))
    x = load(args.a, args.n)
    for reading in observe(x, args.a, args.n, full=args.full):
        print(reading)
    if args.station:
        p = receiver(args.a, args.visit)
        print("optional marker site", p.marker)
        for early in (False, True) if args.n > args.visit else (False,):
            print("early", early, replay(p, args.n, early=early, trim=True))


if __name__ == "__main__":
    main()
