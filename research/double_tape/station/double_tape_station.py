#!/usr/bin/env python3
"""A stationary Rule 30 marker, recurring detector and conditional borrow."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.compass.overview.compass import LEFT, RIGHT, stock
from research.double_relay.guard.double_relay_guard import _back, _bits, _border
from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.dispatch_loop.double_tape_dispatch_loop import _material, _prepend
from research.double_tape.socket_add.double_tape_socket_add import HANDOFF, install
from research.general.orbits.orbits import cone
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row


STEP = 303
CYCLE = 606
TEST = 5911
WORDS = (73498, 73499, 124515)
ALARM = _stock(-308, 286)+_bits(WORDS[1], 17)+_bits(17, 5)
EDGE = "".join(str(stock(-308, t)+2*stock(-307, t)) for t in range(101))


@dataclass(frozen=True)
class Board:
    """A finite light-cone prefix, sufficient through the final gate."""

    row: Row
    count: int
    date: int
    depth: int | None = None
    arithmetic: bool = False

    @property
    def last(self):
        return self.date+STEP*(self.count-1)

    @property
    def contact(self):
        return self.date-STEP-8*self.depth if self.depth is not None else None

    @property
    def wire(self):
        """The actual geometric zero site at tick 5911 on a joint board."""
        if not self.arithmetic:
            raise ValueError("no arithmetic on this board")
        return 15+self.contact-HANDOFF+8*self.depth


class Gate(NamedTuple):
    tick: int
    command: int
    phase: int
    register: int


class Report(NamedTuple):
    hits: tuple[int, ...]
    gates: tuple[Gate, ...]
    wire: int | None
    guard: tuple[int, int] | None
    header: tuple[int, int] | None


def _bit(x):
    if x not in (0, 1):
        raise ValueError("expected one bit")
    return int(x)


def _clock(count):
    _natural(count)
    if count == 0:
        raise ValueError("expected at least one checkpoint")
    return tuple(1+i % 2 for i in range(count))


@lru_cache(maxsize=16)
def _tape(codes, backend):
    """Exact lower tape, independent of initial bit and upper exterior."""
    data = ""
    for code in reversed(codes):
        data = _back(data, STEP, EDGE, backend)+_stock(-308, 286)+_bits(WORDS[code], 17)
    return data


def seed(commands, q, *, tail="", backend="auto"):
    """NAND commands at −22, state at −2. The two seeds differ only at −2."""
    codes = tuple(map(_bit, commands))
    if not codes:
        raise ValueError("empty script")
    lower = _tape(codes, backend)
    return Board(Row(lower+_bits(27321 ^ (8*(1-_bit(q))), 15)+tail, -5-len(lower)),
                 len(codes), 0)


def clock(count, q, *, tail="", backend="auto"):
    """Alternating toggle opcodes. The detector accepts iff the initial bit is zero."""
    lower = _tape(_clock(count), backend)
    return Board(Row(lower+_bits(27321 ^ (8*(1-_bit(q))), 15)+tail, -5-len(lower)),
                 count, 0)


@lru_cache(maxsize=16)
def _plug(d, p, count, backend):
    data = _tape(_clock(count), backend)
    data = _back(data, STEP, EDGE, backend)+_stock(-308, 296)+_bits(531+32*_bit(p), 12)
    return _prepend(data, _material(d), 8*d, backend)


def guarded(count, q, p=0, *, tail="", backend="auto"):
    """A bare bit at +664 and its guard. Site −7 selects the polarity at tick 664."""
    lower = _plug(83, p, count, backend)
    return Board(Row(lower+_bits(2+_bit(q), 2)+tail, 664-len(lower)), count, 967, 83)


def depth(t):
    """Sufficient train length to exclude every earlier alarm by the inverse proof."""
    _natural(t)
    return max(608, 13*((t+7)//8)+4)


@lru_cache(maxsize=8)
def _load(a, k, d, p, count, backend):
    x = install(4**(k+1)-1-a, 0, k)
    t = HANDOFF+8*k
    edge = _border(packed(cone(x.unmarked, x.floor, x.floor+2*t)), t)
    return _back(_plug(d, p, count, backend), t, edge, backend)


def joint(a, n, count, *, k=None, p=0, short=False, backend="auto"):
    """Geometric n and k+1 base-four digits encoding a, at opening zero.

    The lower tape is independent of n. The default uses the certified
    all-time exclusion length. The short version has the same proven
    operation from contact, with its earlier history tested numerically.
    """
    _natural(a, n)
    if k is None:
        k = max(0, (a.bit_length()-1)//2)
    _natural(k)
    if a >= 4**(k+1):
        raise ValueError("operand exceeds the chosen width")
    t = HANDOFF+8*k
    d = 83 if short else depth(t)
    lower = _load(a, k, d, p, count, backend)
    x = install(4**(k+1)-1-a, n, k)
    date = t+8*d+STEP
    # A distant geometric marker outside this entire cone needs no storage.
    upper = x.prefix(date+STEP*(count-1)+t+x.floor-8*d)
    data = lower+cone(upper, x.floor, upper.start+len(upper.data))
    return Board(Row(data, 8*d-t-len(lower), right=upper.right), count, date, d, True)


def tap(c, n, count, *, p=0, tail="", short=False, backend="auto"):
    """Sense c=9*n on the period-101 stock without changing any record site."""
    _natural(c, n)
    if c < 9*n:
        raise ValueError("marker already passed the receiver")
    t = 2020*n+3 if n else 4
    d = 83 if short else depth(t)
    lower = _back(_plug(d, p, count, backend), 3 if n else 4,
                  "230" if n else "2121", backend)+"0"
    if n:
        edge = "".join(str(stock(-5, i)+2*stock(-4, i)) for i in range(101))
        lower = _back(lower, 2020*n, edge, backend)
    date = t+8*d+STEP
    z = 1+8*d-t
    upper = _stock(-5, 5) if n else ""
    if c:
        gap = 202*c-5
        stop = date+STEP*(count-1)-z+1-len(upper)
        upper += _stock(0, min(gap, stop))
        if gap < stop:
            upper += _bits(RIGHT, 5)+tail
    else:
        upper += _bits(LEFT, 31)+tail
    return Board(Row(lower+upper, z-len(lower)), count, date, d)


def observe(board, *, flip=None):
    """Run uninterrupted dynamics. Sample before the optional single-site toggle."""
    first, last = -308-board.last, board.last
    if flip is not None:
        t, j = flip
        if not 0 <= t <= last or not first <= j-t <= last:
            raise ValueError("edit outside the simulated cone")
    assert first == board.row.start
    z = packed(cone(board.row, first, last+1))
    hits, gates = [], []
    target = packed(ALARM)
    wire = guard = header = None
    for t in range(last+1):
        origin = -first-t

        def bit(j):
            return (z >> (origin+j)) & 1

        if (z >> (origin-308)) & ((1 << 308)-1) == target:
            hits.append(t)
        if t >= board.date and (t-board.date) % STEP == 0:
            gates.append(Gate(t, bit(-22), 1-bit(-19), bit(-2)))
        if board.arithmetic and t == TEST:
            wire = bit(board.wire)
        if board.depth is not None:
            if t == board.contact:
                guard = bit(8*board.depth), bit(8*board.depth+1)
            if t == board.date-STEP:
                header = bit(-7), bit(0)
        if flip is not None and t == flip[0]:
            z ^= 1 << (origin+flip[1])
        z ^= (z >> 1) | (z >> 2)
    return Report(tuple(hits), tuple(gates), wire, guard, header)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("--count", type=int, default=5)
    parser.add_argument("--k", type=int)
    parser.add_argument("--short", action="store_true")
    parser.add_argument("--edit", action="store_true")
    args = parser.parse_args()
    x = joint(args.a, args.n, args.count, k=args.k, short=args.short)
    print(observe(x, flip=(TEST, x.wire) if args.edit else None))


if __name__ == "__main__":
    main()
