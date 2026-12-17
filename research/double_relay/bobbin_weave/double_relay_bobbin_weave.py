"""Iterated binary sweeps in eight cyclic-tag phases.

The replay executes both generations of literal source commands. The
polynomial routines only compute the growing example's control bits.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from typing import Callable

from research.general.rule30.rule30 import Program, binary

X = ("10000000", "01000000")
A = ("00100000", "00010000")
SPACER = "0000"


def encode(word):
    """The eight-bit record of every binary input letter."""
    return "".join(X[int(b)] for b in binary(word))


def _phase(p):
    if p not in (0, 1):
        raise ValueError("expected a bit")
    return int(p)


def _records(word):
    return "".join(A[int(b)] for b in binary(word))


def _generation(program, phase, tape):
    for phase, tape in program.states(tape, len(tape), phase):
        pass
    return phase, tape


@dataclass(frozen=True)
class Machine:
    """Integer bits p, q and a. The first bit stays fixed within a sweep."""
    delta: Callable[[int, int], int]
    out: Callable[[int, int, int], str]

    def route(self, p, a):
        switch = _phase(self.delta(p, a))
        return (_records(self.out(p, 0, a)) + SPACER + _records(self.out(p, 1, a))
                + ("" if switch else SPACER))

    @property
    def program(self):
        rules = []
        for p in (0, 1):
            rules.extend(self.route(p, a) for a in (0, 1))
            rules.extend(("" if p else X[a]) for a in (0, 1))
        return Program(tuple(rules))

    def turn(self, p, word):
        q = _phase(p)
        parts = []
        for a in map(int, binary(word)):
            parts.append(binary(self.out(p, q, a)))
            q ^= _phase(self.delta(p, a))
        return q, "".join(parts)

    def replay(self, p, word):
        """Cross-check both full generation boundaries against raw source steps."""
        program = self.program
        phase = 4*_phase(p)
        encoded = encode(word)
        script = "".join(self.route(p, int(a)) for a in word)
        mid = _generation(program, phase, encoded)
        if mid != (phase, script):
            raise AssertionError(("first pass", mid))
        end = _generation(program, *mid)
        q, v = self.turn(p, word)
        if end != (4*q, encode(v)):
            raise AssertionError(("second pass", end, q, v))
        return q, v


def track(pattern):
    """Select even positions on phase 0 and odd positions on phase 4."""
    binary(pattern)

    def emit(p, q, a):
        return "" if q else pattern if p and a else str(a)

    return Machine(lambda p, a: 1, emit)


PREFIX = Machine(lambda p, a: a, lambda p, q, a: str(p ^ q ^ a)+"0"*(2+2*p))


def _power(n, order):
    """(1+y)^n in F2[y] modulo y^order, coefficient i in bit i."""
    z = 1
    while n:
        bit = n & -n
        if bit >= order:
            break
        z ^= z << bit
        n -= bit
    return z & ((1 << order)-1)


def _basis(f, order, scale=1):
    """Substitute (1+y)^scale for the variable of polynomial f."""
    result = 0
    while f:
        bit = f & -f
        result ^= _power((bit.bit_length()-1)*scale, order)
        f -= bit
    return result


def _compose(f, d, order):
    """Substitute (1+y)^d+1, which has zero constant coefficient."""
    return _basis(_basis(f, order), order, d)


def _quotient(f, unit, order):
    """Divide truncated f by a power series with constant term one."""
    result = 0
    mask = (1 << order)-1
    while f:
        bit = f & -f
        result ^= bit
        f ^= (unit*bit) & mask
    return result


def instructions(word, count, p=0):
    """Read the next count global instructions without expanding the tape."""
    p = _phase(p)
    if count < 0:
        raise ValueError("negative count")
    n = len(binary(word))
    f = _basis(int(word[::-1] or "0", 2), count)
    out = []
    for order in range(count, 0, -1):
        d, e = 3+2*p, f & 1
        n *= d
        numerator = _compose(f, d, order) ^ (e*_power(n, order))
        denominator = _power(d, order) ^ 1
        f = _quotient(numerator >> 1, denominator >> 1, order-1)
        p ^= e
        out.append(str(p))
    return "".join(out)


def initial_word(goal, p=0):
    """The unique length-n tape producing the given n successive instructions."""
    p = _phase(p)
    n = len(binary(goal))
    history = []
    for b in map(int, goal):
        d = 3+2*p
        history.append((n, d, p ^ b))
        p, n = b, n*d
    f = 0
    for order, (width, d, e) in enumerate(reversed(history), start=1):
        inverse = pow(d, -1, 1 << (order-1).bit_length())
        f = (_compose(f, inverse, order-1) << 1) ^ (e*_power(width, order))
    if not history:
        return ""
    return f"{_basis(f, len(goal)):0{len(goal)}b}"[::-1]


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("goal", nargs="?", default="11010010")
    cli.add_argument("--extra", type=int, default=16)
    args = cli.parse_args()
    seed = initial_word(args.goal)
    print("word", seed)
    print("successive phases / 4", instructions(seed, len(args.goal)+args.extra))
