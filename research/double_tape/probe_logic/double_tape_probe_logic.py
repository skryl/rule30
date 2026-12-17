#!/usr/bin/env python3
"""Decoder-free carry pairs and a retained nonlinear three-site gate."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay.guard.double_relay_guard import _bits
from research.double_tape.overview.double_tape import _natural
from research.double_tape.probe_counter.double_tape_probe_counter import _states, calibrate
from research.double_tape.probe_distance.double_tape_probe_distance import STEP, countdown
from research.general.orbits.orbits import cone, sample
from research.general.packets.relay import evolve, packed
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS
from research.two.five_joint.two_five_joint import ACCEPT
from research.two.five_zero.two_five_zero import _prepare

RETURN = 8*STEP


def _binary(*bits):
    if any(b not in (0, 1) for b in bits):
        raise ValueError("expected bits")


def ripple(k, age=0):
    """Four input pairs and one return on an unmarked strip, no mask decoder."""
    _natural(k, age)
    c = calibrate(k+5)
    upper, lower = c.taps[-2:]
    interval = 8 << k
    values = []
    for i, x in enumerate(_states(c.size, age+4*interval)):
        if i >= age and (i-age) % interval == 0:
            values.append((x >> (upper-lower) & 1)+2*(x & 1))
    direction = (values[1]-values[0]) % 4
    if direction not in (1, 3) or values != [(values[0]+direction*i) % 4 for i in range(5)]:
        raise AssertionError("raw carry pair did not count")
    return upper, lower, tuple(values)


def bits(u, v, w):
    _binary(u, v, w)
    return 31320+32*u+2*v+w


def install(u, v, w, n, *, left="0", tail=None):
    upper = countdown(0, n, tail=tail)
    return Row(_bits(bits(u, v, w), 15)+upper.data, -17, left, upper.right)


def gate(u, v, w, n=8, backend="auto", *, change=(), full=True):
    """Replace either or both gate inputs at tick 21, after sampling."""
    _binary(u, v, w)
    _natural(n)
    if full and n < 8:
        raise ValueError("the return needs eight positive openings")
    if any(j not in (-17, -16) for j in change):
        raise ValueError("edit rays -17 and -16 at tick 21")
    windows = [(21, 4, 3), (22, 5, 1)]
    if full:
        windows.append((RETURN, RETURN-17, 15))
    words = sample(install(u, v, w, n), windows, backend,
                   flips=[(21, j+21) for j in change])[1]
    held, carry, enable = map(int, words[0])
    if (held, carry, enable) != (w, v ^ (1-u), 1-u):
        raise AssertionError("wrong gate operands")
    held ^= change.count(-17) % 2
    carry ^= change.count(-16) % 2
    out = int(words[1])
    if out != held ^ (carry | enable):
        raise AssertionError("wrong local Rule 30 gate")
    result = 1-u, carry, out
    if full and packed(words[2]) != bits(*result):
        raise AssertionError("the written bits were not retained")
    return result


@lru_cache(maxsize=2)
def _east(n):
    """Exact tick-21 suffix, including the temporal shift of the periodic tail."""
    _natural(n)
    x = install(0, 0, 1, n+8)
    stop = x.start+len(x.data)
    width = stop+11
    raw = evolve(packed(cone(x, -11, stop+101+42)), 21)
    s = _bits(raw & ((1 << (width+101))-1), width+101)
    return s[:width], s[width:]


@dataclass(frozen=True)
class Receiver:
    tape: str
    turns: int
    rounds: int

    @property
    def shift(self):
        return len(self.tape)-66*self.turns+17

    @property
    def date(self):
        return 13*self.turns+4

    def board(self, u, b, n=0):
        """Only the data cell and the three enable cells vary at fixed n."""
        _binary(u, b)
        body, tail = _east(n)
        inputs = _bits(1+2*b+52*(1-u), 6)
        return Row(self.tape+inputs+body, -66*self.turns, "10", tail)


@lru_cache(maxsize=1)
def receiver():
    # As in the other Five replays, use the exact shorter guard overlap test.
    return Receiver(*_prepare(Row("11", -17), -17, 1, ACCEPT))


@dataclass(frozen=True)
class Contact:
    tick: int
    output: int
    states: tuple
    hit: bool
    retained: tuple | None


def replay(u, b, n=0, backend="auto", *, full=False):
    """Run the common detector and optionally wait for the full panel return."""
    p = receiver()
    x = p.board(u, b, n)
    windows = [(1, p.shift-16, 1)]
    windows += [(13*r, 6*(p.turns-r), 8) for r in (p.rounds, p.rounds+len(ACCEPT))]
    windows.append((p.date, -64, 137))
    if full:
        windows.append((RETURN-21, RETURN-21+p.shift-17, 15))
    words = sample(x, windows, backend)[1]
    output = int(words[0])
    states = tuple(PACKETS.index(packed(s)) for s in words[1:3])
    hit = packed(words[3]) == DETECTOR
    if output != (u & (1-b)) or states[0] != 4*output or (states[1] == 0) != hit or hit != bool(output):
        raise AssertionError("joint output and stationary detector disagree")
    retained = None
    if full:
        retained = 1-u, b, output
        if packed(words[4]) != bits(*retained):
            raise AssertionError("lost the output at the return")
    return Contact(p.date, output, states, hit, retained)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=0)
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--ripple", type=int, metavar="LAYER")
    args = parser.parse_args()
    if args.ripple is not None:
        print("raw pair", ripple(args.ripple))
    p = receiver()
    print("data site", p.shift-16, "enable sites", [p.shift+j for j in (-15, -13, -12)])
    for u in (0, 1):
        for b in (0, 1):
            print("enable", u, "data", b, replay(u, b, args.count, full=args.full))


if __name__ == "__main__":
    main()
