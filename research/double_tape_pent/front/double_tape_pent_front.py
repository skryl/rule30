"""Five packet states across a blank interval of any certified width."""
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.compass.overview.compass import stock
from research.double_tape_pent.overview.double_tape_pent import (DECODE, ENCODE, EXPAND, LABEL, RELEASE, _dense,
                              _mode, _read, _stock, install)
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import compile_map
from research.watch_head.fork.watch_head_fork import undo

WIDTH = (10, 9, 10, 8, 11)
SENT = (19, 59, 275, 96, 1408)
PHASE = ((531, 123, 787, 96, 1408), (635, 275, 891, 96, 384),
         (787, 379, 531, 96, 1408))
MAPS = (((4, 3, 1, 2, 0), (1, 2, 4, 0, 3)),
        ((3, 1, 0, 2, 0), (2, 4, 2, 0, 3)),
        ((1, 0, 4, 2, 0), (4, 2, 1, 0, 3)))
KEYS = (
    (0, "00000002002002020"),
    (0, "00000000000202202"),
    (103, "000222"),
    (1, "00000000002020000"),
    (0, "00000002212000100"),
    (0, "00000100021000220"),
    (0, "00000010102020002"),
    (0, "00002002001210000"),
    (1, "00000000000001012"),
)


@dataclass(frozen=True)
class Cell:
    """The variable part of a segment between two ordinary packets."""

    gap: int
    digit: int = 1

    def __post_init__(self):
        if type(self.gap) is not int or self.gap < 4 or self.gap % 4 == 3:
            raise ValueError("expected k >= 4 with k mod 4 in 0, 1, 2")
        if self.digit not in (0, 1):
            raise ValueError("expected a binary digit")

    @property
    def ticks(self):
        return 66+self.gap

    @property
    def drift(self):
        return 30+self.gap

    def load(self, target, backend="auto"):
        controls = _dense((66332, 467330, 364618, 140453), target, backend)
        d = str(int(self.digit))
        near = undo(1, controls[:-1], d, backend)+d+"0"
        lower = undo(self.gap, near, "0", backend)+"0"*(2*self.gap)
        return _dense((441872,), lower, backend)


@dataclass(frozen=True)
class Train:
    """One release, any number of remote contacts, and one stationary return."""

    cells: tuple[Cell, ...]

    def __post_init__(self):
        object.__setattr__(self, "cells", tuple(self.cells))
        if any(not isinstance(c, Cell) for c in self.cells):
            raise ValueError("expected a sequence of Cell objects")

    @property
    def period(self):
        return 5836+sum(c.ticks+10*c.drift for c in self.cells)

    @property
    def drift(self):
        return 404+sum(c.drift for c in self.cells)

    def load(self, target="", backend="auto"):
        edge, data = _stock(self.drift)
        data += "".join(str(stock(i)) for i in range(-71, -61))+"0111011"
        if target:
            data = undo(808+10*self.drift, target, edge, backend)+data
        lower = _dense(EXPAND, data, backend)
        for c in reversed(self.cells):
            lower = c.load(lower, backend)
        result = _dense(RELEASE, lower, backend)
        if len(result) != len(target)+self.period:
            raise AssertionError("unbalanced five-state return")
        return result

    def contacts(self, t=0, station=-2):
        """Absolute (tick,site) for each rewritten command, from geometry alone."""
        t, j = t+533, station-246
        for c in self.cells:
            yield t+14+c.gap, j-7-c.gap
            t, j = t+c.ticks, j-c.drift

    def evaluate(self, q):
        if q not in range(5):
            raise ValueError("expected one of the five states")
        s = LABEL[q]
        for c in self.cells:
            s = MAPS[c.gap % 4][c.digit][s]
        return DECODE[s]


def of_gaps(n, offsets):
    return tuple(Cell(4+int(r)+(4*n if i == 0 else 0)) for i, r in enumerate(offsets))


def key(k):
    return of_gaps(*KEYS[k])


def program(values):
    """Compile a mapping on moving packets using only the blank lengths."""
    return tuple(c for k in compile_map(values) for c in key(k))


def table(values):
    """All 3125 stationary maps, 41126 ticks each. No low pending digits."""
    values = tuple(values)
    if len(values) != 5 or any(t not in range(5) for t in values):
        raise ValueError("expected five destination states in 0..4")
    return Train(program(tuple(ENCODE[values[i]] for i in LABEL)))


class Reading(NamedTuple):
    tick: int
    site: int
    incoming: int
    digit: int
    written: int
    answer: int


@lru_cache(maxsize=8)
def _lower(train, backend):
    return train.load(backend=backend)


def replay(train, state, *, edits=(), backend="auto", left="0", right="0"):
    """Read the actual sent, crossed, rewritten, answered and returned rows.

    Optional edits occur after observing the selected command bit.
    """
    row = install(_lower(train, backend), state, left, right)
    edits = set(edits)
    if any(i not in range(len(train.cells)) for i in edits):
        raise ValueError("unknown contact")
    ticks = list(train.contacts())
    flips = [ticks[i] for i in sorted(edits)]
    windows = [(533, -248, 8)]
    for (t, j), c in zip(ticks, train.cells):
        windows.extend(((t-c.gap-1, j-c.gap-1, 2*c.gap+13),
                        (t-1, j-1, 13), (t, j-18, 19),
                        (t+52, j-23, 8)))
    windows.extend(_mode(train.period))
    words = iter(sample(row, windows, backend, flips=flips)[1])
    packet = PACKETS.index(packed(next(words)))
    if packet != LABEL[state]:
        raise AssertionError("wrong release")
    records = []
    for i, ((t, j), c) in enumerate(zip(ticks, train.cells)):
        g, r, w = c.gap, c.gap % 4, WIDTH[packet]
        a, b, word, ans = next(words), next(words), packed(next(words)), packed(next(words))
        d = str(int(c.digit))
        if (a[:2*g+2] != d+"0"*(2*g+1) or packed(a[2*g+2:2*g+2+w]) != SENT[packet]
                or b[:2] != d+"0" or packed(b[2:2+w]) != PHASE[r][packet]):
            raise AssertionError("incorrect moving front or gap")
        pin = c.digit ^ (packet < 3)
        if word != 66332 + (pin << 18):
            raise AssertionError("incorrect rewritten command")
        answer = PACKETS.index(ans)
        if answer != MAPS[r][c.digit ^ (i in edits)][packet]:
            raise AssertionError("incorrect packet reply")
        records.append(Reading(t, j, packet, c.digit, pin, answer))
        packet = answer
    final = _read(words)[0]
    if final != DECODE[packet]:
        raise AssertionError("incorrect stationary return")
    return final, tuple(records)


if __name__ == "__main__":
    demo = table((1, 2, 3, 4, 0))
    for q in range(5):
        value, log = replay(demo, q)
        print("phase", q, "contacts", len(log), "returned", value, "at", demo.period)
