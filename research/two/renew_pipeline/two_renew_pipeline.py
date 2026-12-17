"""Pipelined signed binary arithmetic and a programmable three-way branch."""
from dataclasses import dataclass
from itertools import chain
from typing import NamedTuple

from research.general.orbits.orbits import cone
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_device_stream.two_five_device_stream import exterior, prefix

ROTATE = 140453
ROUTES = (6787, 42209, 291768, 331580, 331068, 291736, 304353, 6819)


@dataclass(frozen=True)
class Job:
    """The operand has one low and k high bits. Policy 3 routes zero to DEC."""

    n: int
    k: int
    policy: int = 3

    def __post_init__(self):
        if self.k < 0 or not 0 <= self.n < (2 << self.k):
            raise ValueError("operand does not fit")
        if self.policy not in range(8):
            raise ValueError("policy must have three bits")

    @property
    def cost(self):
        return 14+8*self.k

    def commands(self):
        yield 31801+((self.n & 1) << 18)
        yield from (ROTATE, 26987, ROTATE)
        for i in range(1, self.k+2):
            yield 170986+(((self.n >> i) & 1) << 18)
            yield from (434273, 436649, ROTATE, ROTATE, ROTATE, ROTATE, ROTATE)
        yield from (ROUTES[self.policy], ROTATE)


def program(jobs):
    return tuple(chain.from_iterable(j.commands() for j in jobs))


def periodic(pre, cycle, **options):
    """Compute a western period. The repeated-window search can be enormous."""
    return exterior(program(pre), program(cycle), **options)


def address(jobs, j, digit):
    """The written cell for a high digit, numbered from one after the low bit."""
    if j not in range(len(jobs)) or digit not in range(1, jobs[j].k+1):
        raise ValueError("expected an existing job and high digit")
    t = sum(q.cost for q in jobs[:j])+4+8*(digit-1)
    return 13*t+3, 2-6*t


class Reading(NamedTuple):
    debit: bool
    operand: int
    first: int
    second: int
    underflow: bool
    zero: bool
    next_debit: bool

    @property
    def amount(self):
        return 0 if self.underflow else self.first

    @property
    def residual(self):
        return 0 if self.zero else self.second


def replay(jobs, debit, *, edit=None, backend="auto"):
    """Read both words, physical packet pins and next sign in one Rule 30 cone.

    An edit takes a zero-based job and high digit numbered from one.
    It toggles a single first-result cell just before the next subtraction.
    """
    jobs = tuple(jobs)
    patch = None if edit is None else address(jobs, *edit)
    tape = program(jobs)
    row = prefix(tape, 1 if debit else 2, backend)
    lo = row.start
    z = int(cone(row, lo, 8+13*len(tape))[::-1], 2)
    t = 0
    out = []

    def sign():
        s = PACKETS.index((z >> (-lo-19*t)) & 255)
        if s not in (1, 2):
            raise AssertionError("invalid sign packet")
        return s == 1

    def advance(n):
        nonlocal z
        for _ in range(n):
            z ^= (z >> 1) | (z >> 2)

    for job in jobs:
        before = sign()
        raw = first = second = 0
        for i in range(job.k+2):
            j = -lo-19*t-1
            raw |= ((z >> j) & 1) << i
            advance(3)
            if patch == (13*t+3, 2-6*t):
                z ^= 1 << j
            first |= ((z >> j) & 1) << i
            advance(1)
            second |= ((z >> j) & 1) << i
            width = 8 if i else 4
            advance(13*width-4)
            t += width
        packet = (z >> (-lo-19*t)) & 255
        underflow, zero = bool(packet & 4), bool(packet & 136)
        advance(26)
        t += 2
        out.append(Reading(before, raw, first, second, underflow, zero, sign()))
    return tuple(out)
