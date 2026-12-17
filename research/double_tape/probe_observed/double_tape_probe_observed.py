#!/usr/bin/env python3
"""Replay a retained low digit feeding both its high bit and a fixed detector."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.probe_distance.double_tape_probe_distance import GAP, STEP
from research.double_tape.probe_wheel.double_tape_probe_wheel import _digit, code, install
from research.general.orbits.orbits import first, sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS
from research.two.five_joint.two_five_joint import ACCEPT
from research.two.five_zero.two_five_zero import _prepare


@dataclass(frozen=True)
class Program:
    m: int
    lower: str
    turns: int
    rounds: int

    @property
    def phase(self):
        return (self.m+1) % 4

    @property
    def shift(self):
        return len(self.lower)-66*self.turns+9

    @property
    def date(self):
        return 13*self.turns+4

    @property
    def marker(self):
        return self.shift+14+GAP*self.m

    @property
    def edit(self):
        t = STEP*self.m+16
        return t, self.shift+t-7

    def board(self, n):
        _natural(n)
        if n < self.m:
            raise ValueError("select a visit through zero")
        x = install(n, self.phase)
        return Row(self.lower+x.data[1:], -66*self.turns, "10", x.right)

    def switched(self, early):
        """A common later marker, plus an optional single-site change."""
        x = self.board(self.m+1)
        j = self.marker-x.start
        if x.data[j] != "1":
            raise AssertionError("incorrect eastern stock phase")
        if not early:
            return x
        return Row(x.data[:j]+"0"+x.data[j+1:], x.start, x.left, x.right)


@lru_cache(maxsize=4)
def program(m):
    """Use the existing finite overlap check to shorten the guard in replays."""
    _natural(m)
    ref = install(m+1, (m+1) % 4)
    return Program(m, *_prepare(ref, -9, STEP*m+17, ACCEPT))


@dataclass(frozen=True)
class Trace:
    amounts: tuple[int, ...]
    sample: int
    written: int
    wire: int
    states: tuple[int, int]
    hit: bool
    next_amount: int | None


def replay(p, row, *, edit=False, backend="auto"):
    t, origin = STEP*p.m, p.shift
    openings = [(STEP*i, origin+STEP*i-10, 8) for i in range(p.m+1)]
    windows = openings+[(t+11, origin+t+11, 1), (t+16, origin+t+6, 4),
                        (t+17, origin+t+8, 1)]
    windows += [(13*u, 6*(p.turns-u), 8) for u in (p.rounds, p.rounds+len(ACCEPT))]
    windows += [(p.date, -64, 137), (t+STEP, origin+t+STEP-10, 8)]
    order = sorted(windows)
    data = dict(zip(order, sample(row, order, backend, flip=p.edit if edit else None)[1]))
    words = iter(data[w] for w in windows)
    amounts = []
    for _ in openings:
        w = packed(next(words))
        v = _digit(w)+4*(w & 1)
        if w != code(v, False) or (amounts and v != (amounts[-1]-1) % 8):
            raise AssertionError("broken retained arithmetic")
        amounts.append(v)
    zero = int(next(words))
    early = packed(next(words))
    wire = int(next(words))
    states = tuple(PACKETS.index(packed(next(words))) for _ in range(2))
    hit = packed(next(words)) == DETECTOR
    u = _digit(early) ^ int(edit)
    if amounts[-1] % 4 != 1 or _digit(early) != zero or wire != (u == 0):
        raise AssertionError("the carry wire did not read the written digit")
    if states[0] != 4*wire or hit != (states[1] == 0) or hit != bool(wire):
        raise AssertionError("the packet path and detector disagree")
    later = None
    if not zero:
        later = u+4*((early & 1) ^ wire)
        if packed(next(words)) != code(later, False):
            raise AssertionError("the physical return lost the carried bit")
    return Trace(tuple(amounts), zero, u, wire, states, hit, later)


def first_test(p, row, *, edit=False, backend="auto"):
    """Check the last 64 sites of the detector through the scheduled alarm."""
    word = f"{DETECTOR:0137b}"[::-1][-64:]
    return first(row, word, p.date, backend, site=9, flip=p.edit if edit else None)[1]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("visit", type=int)
    parser.add_argument("--first", action="store_true")
    args = parser.parse_args()
    p = program(args.visit)
    print("detector date", p.date, "marker", p.marker, "low-bit edit", p.edit)
    for early in (False, True):
        row = p.switched(early)
        for edit in (False, True):
            print("early", early, "edit", edit, replay(p, row, edit=edit))
            if args.first:
                print("first suffix match", first_test(p, row, edit=edit))


if __name__ == "__main__":
    main()
