"""Stationary multiplication by three and exact 2-adic division by three."""
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.double_tape_pent.overview.double_tape_pent import _dense, _mode, _read, install
from research.double_tape_pent.front.double_tape_pent_front import Cell, Train
from research.double_tape.remote.double_tape_remote import patch
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS
from research.watch_head.fork.watch_head_fork import undo


PACKET = (2, 4, 3, 0)
ENTER = (2, 3, 4, 0)
EXIT = (0, 2, 1, 4)
WORDS = ((109573, 117591, 280020, 140453, 140453, 140453),
         (55140, 322553, 140453, 140453, 140453, 140453))


@dataclass(frozen=True)
class Reader(Cell):
    commands: tuple = WORDS[1]

    @property
    def ticks(self):
        return 14+self.gap+13*len(self.commands)

    @property
    def drift(self):
        return 6+self.gap+6*len(self.commands)

    def load(self, target, backend="auto"):
        controls = _dense(self.commands, target, backend)
        d = str(int(self.digit))
        near = undo(1, controls[:-1], d, backend)+d+"0"
        lower = undo(self.gap, near, "0", backend)+"0"*(2*self.gap)
        return _dense((441872,), lower, backend)


@dataclass(frozen=True)
class Pass:
    """One pending input digit for each bit position in the supplied word."""
    x: int
    n: int
    divide: bool = True
    gap: int = 4

    def __post_init__(self):
        if type(self.n) is not int or self.n < 0:
            raise ValueError("expected a nonnegative number of bits")
        if type(self.x) is not int or self.x < 0 or self.x.bit_length() > self.n:
            raise ValueError("integer does not fit the supplied width")
        if type(self.gap) is not int or self.gap < 4 or self.gap % 4:
            raise ValueError("expected a positive multiple of four")
        if self.divide not in (0, 1):
            raise ValueError("expected a direction bit")

    @property
    def period(self):
        return 5836+(512+11*self.gap)*self.n

    def cells(self):
        return tuple(Reader(self.gap, 1-((self.x >> i) & 1), WORDS[self.divide])
                     for i in range(self.n))

    def load(self, target="", backend="auto"):
        return Train(self.cells()).load(target, backend)

    def contacts(self, t=0, station=-2):
        return Train(self.cells()).contacts(t, station)


class Reading(NamedTuple):
    source: int
    written: int
    stored: int
    carry: int


class Result(NamedTuple):
    value: int
    phase: int
    charge: int
    digits: tuple[Reading, ...]


@lru_cache(maxsize=8)
def _lower(p, backend):
    return p.load(backend=backend)


def replay(p, *, initial=0, edit=None, backend="auto", left="0", right="0"):
    """Check both live registers, all commands, and the stationary return.

    The optional edit complements the specified command after sampling it.
    """
    if initial not in range(4):
        raise ValueError("expected a register pair in 0..3")
    if edit is not None and edit not in range(p.n):
        raise ValueError("unknown write")
    pins = tuple(p.contacts())
    row = install(_lower(p, backend), ENTER[initial], left, right)
    windows = [(533, -248, 8)]
    for t, j in pins:
        windows.extend(((t-1-p.gap, j-p.gap-1, 2*p.gap+2), (t, j-18, 19), (t+78, j-35, 8)))
    windows.extend(_mode(p.period))
    flip = None if edit is None else pins[edit]
    words = iter(sample(row, windows, backend, flip=flip)[1])
    if PACKETS.index(packed(next(words))) != PACKET[initial]:
        raise AssertionError("incorrect release")
    a, c = initial % 2, initial // 2
    value = 0
    data = []
    for i in range(p.n):
        pending, word, packet = next(words), packed(next(words)), next(words)
        x = 1-int(pending[0])
        if int(pending[1:], 2) or x != ((p.x >> i) & 1):
            raise AssertionError("incorrect input or blank interval")
        w = word >> 18
        if w != x ^ a ^ c or word != WORDS[p.divide][0]+(w << 18):
            raise AssertionError("incorrect rewritten command")
        z = (w if p.divide else x) ^ (i == edit)
        stored = int(packet[2] == "1" or packet[7] == "1")
        carry = int(packet[5]) ^ stored
        if stored != z or carry != (a+c+z)//2:
            raise AssertionError("wrong digit or carry")
        a, c = stored, carry
        if PACKETS.index(packed(packet)) != PACKET[a+2*c]:
            raise AssertionError("incorrect packet")
        data.append(Reading(x, w, a, c))
        value |= (w ^ (i == edit)) << i
    phase = _read(words)[0]
    if phase != EXIT[a+2*c]:
        raise AssertionError("incorrect return")
    return Result(value, phase, a+c, tuple(data))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--multiply", action="store_true")
    parser.add_argument("--width", type=int)
    parser.add_argument("--gap", type=int, default=4)
    parser.add_argument("--edit", type=int)
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    n = max(1, args.x.bit_length()) if args.width is None else args.width
    p = Pass(args.x, n, not args.multiply, args.gap)
    report = replay(p, edit=args.edit)
    print("word", report.value, "charge", report.charge, "phase", report.phase, "at", p.period)
    if args.scan:
        board = patch([p], ENTER[0])
        sites = tuple(p.contacts(station=board.station))
        flip = sites[args.edit] if args.edit is not None else None
        print("candidate tick", board.date, "first hit", board.first(flip=flip))
