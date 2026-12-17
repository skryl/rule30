"""One stationary pass per digit of a triple or its 2-adic quotient."""
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.double_tape_pent.overview.double_tape_pent import ENCODE, LABEL, install, tape
from research.double_tape_pent.front.double_tape_pent_front import Train
from research.double_tape_pent.prime.double_tape_pent_prime import Reader
from research.double_tape.remote.double_tape_remote import patch
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS


PHASE = (0, 4, 3, 1)
COMMANDS = ((247415, 315802, 136205) + (140453,)*7,
            (228259, 513644, 390096, 140453, 137865, 271739, 140453, 140453, 138087, 140453))


@dataclass(frozen=True)
class Pass:
    bit: int
    divide: bool = True
    gap: int = 4

    def __post_init__(self):
        if self.bit not in (0, 1) or self.divide not in (0, 1):
            raise ValueError("expected a digit and direction bit")
        if type(self.gap) is not int or self.gap < 4 or self.gap % 4:
            raise ValueError("expected a positive multiple of four")

    @property
    def period(self):
        return 6640+11*self.gap

    def contact(self, tick=0, station=-2):
        return tick+547+self.gap, station-253-self.gap

    def load(self, target="", backend="auto"):
        op = Reader(self.gap, 1-self.bit, COMMANDS[self.divide])
        return Train((op,)).load(target, backend)


def number(x, n=None, divide=True, gap=4):
    """Low bits first. Optional extra width pads with high zeros."""
    if type(x) is not int or x < 0:
        raise ValueError("expected a nonnegative integer")
    if n is None:
        n = max(1, x.bit_length())
    if type(n) is not int or n < x.bit_length():
        raise ValueError("the number must fit the width")
    return tuple(Pass((x >> i) & 1, divide, gap) for i in range(n))


def register(raw):
    """Read exactly the three stationary sites -2, +7 and +27."""
    a, b, c = int(raw[0]), int(raw[9]), int(raw[29])
    return int(a and (not b or c)), int(a and (not b or not c))


class Reading(NamedTuple):
    tick: int
    source: int
    written: int
    saved: int
    carry: int


class Result(NamedTuple):
    value: int
    register: tuple
    records: tuple[Reading, ...]


@lru_cache(maxsize=5)
def _tape(ops, backend):
    return tape(ops, backend)


def replay(ops, *, initial=0, edit=None, reset=None, backend="auto", left="0", right="0"):
    """Sample one orbit. Optional changes occur after observing the selected site.

    edit=i complements the remote write on pass i. reset=i clears the
    nonzero stationary phase just before pass i by toggling site -2.
    """
    ops = tuple(ops)
    if initial not in range(4):
        raise ValueError("expected a register pair")
    if any(i is not None and i not in range(len(ops)) for i in (edit, reset)):
        raise ValueError("pass index out of range")
    row = install(_tape(ops, backend), PHASE[initial], left, right)
    t = 0
    windows, flips = [(0, -2, 30)], []
    for i, p in enumerate(ops):
        u, j = p.contact(t)
        if i == reset:
            flips.append((t, -2))
        if i == edit:
            flips.append((u, j))
        t += p.period
        windows.extend(((u-14-p.gap, -248, 8), (u-1-p.gap, j-1-p.gap, 2*p.gap+2),
                        (u, j-18, 19), (u+130, j-59, 8), (t, -2, 30)))
    words = iter(sample(row, windows, backend, flips=flips)[1])
    records = []
    a, c = register(next(words))
    if a+2*c != initial:
        raise AssertionError("unexpected initial state")
    value = 0
    t = 0
    for i, p in enumerate(ops):
        if i == reset:
            if not (a or c):
                raise ValueError("clearing requires a nonzero stationary phase")
            a, c = 0, 0
        incoming, pending, command, outgoing, raw = (next(words) for _ in range(5))
        if PACKETS.index(packed(incoming)) != LABEL[PHASE[a+2*c]]:
            raise AssertionError("wrong release")
        x = 1-int(pending[0])
        if int(pending[1:], 2) or x != p.bit:
            raise AssertionError("wrong pending bit or spacer")
        w = packed(command) >> 18
        if w != (a ^ c ^ x) or packed(command) != COMMANDS[p.divide][0]+(w << 18):
            raise AssertionError("wrong arithmetic command")
        z = (w if p.divide else x) ^ (i == edit)
        q = register(raw)
        if q != (z, (a+c+z)//2):
            raise AssertionError("the stored digit or carry did not return")
        a, c = q
        if PACKETS.index(packed(outgoing)) != ENCODE[PHASE[a+2*c]]:
            raise AssertionError("wrong packet at the start of the return")
        value |= (w ^ (i == edit)) << i
        t += p.period
        records.append(Reading(t, x, w, a, c))
    return Result(value, (a, c), tuple(records))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--width", type=int)
    parser.add_argument("--gap", type=int, default=4)
    parser.add_argument("--multiply", action="store_true")
    parser.add_argument("--edit", type=int)
    parser.add_argument("--reset", type=int)
    parser.add_argument("--alarm", action="store_true")
    parser.add_argument("--scan", action="store_true", help="check every detector placement through the candidate tick")
    args = parser.parse_args()
    passes = number(args.x, args.width, not args.multiply, args.gap)
    result = replay(passes, edit=args.edit, reset=args.reset)
    print("tick input write saved carry")
    for rec in result.records:
        print(*rec)
    print("result", result.value, "register", result.register)
    if args.alarm or args.scan:
        if args.reset is not None and args.edit is not None:
            parser.error("choose one edit for the terminal test")
        b = patch(passes, PHASE[0])
        flip = None
        if args.edit is not None:
            flip = passes[args.edit].contact(sum(p.period for p in passes[:args.edit]), b.station)
        if args.reset is not None:
            flip = (sum(p.period for p in passes[:args.reset]), b.station)
        print("candidate tick", b.date, "terminal zero", b.result(flip=flip))
        if args.scan:
            print("first hit", b.first(flip=flip))
