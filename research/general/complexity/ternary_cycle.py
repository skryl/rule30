"""Count triple intersections and mark the first hit at a fixed physical date.

The three words can have unrelated repetition structure. Every digit
occupies four consecutive records of the metered ternary adder.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from .succinct import Copies, Join, Lit, Word, bit
from .ternary_meter import BLOCK, STEP, Meter, State, gate, monitor, read, windows


def spread(w: Word, late=False):
    """Perform the fixed four-record substitution on the compressed word."""
    if isinstance(w, Lit):
        return Lit("".join("0"+c+"00" if late else c+"100" for c in w.bits))
    if isinstance(w, Join):
        return Join(spread(w.left, late), spread(w.right, late))
    return Copies(w.count, spread(w.block, late))


def install(u, v, w):
    return Meter((spread(u), spread(v), spread(w, True)))


class Cycle(NamedTuple):
    count: int
    xor: int
    product: int
    first: int
    after: int


def flash(j, q):
    tick = 116796 + STEP*j + 12*q
    return tick, tick - 165293 - BLOCK*j, 1


def replay(u, v, w, rounds, backend="auto"):
    if rounds <= 0:
        raise ValueError("expected a positive number of operations")
    s = install(u, v, w)
    probes = list(windows(4*rounds))
    probes.extend(flash(i, q) for i in range(4*rounds) for q in range(i+1))
    probes.sort()
    name, raw = sample(s.row(4*rounds), probes, backend)
    cells = dict(zip(probes, raw))
    states = [read(cells, j) for j in range(4*rounds+1)]
    if states[0] != State(0, 0):
        raise ArithmeticError("invalid initial state")
    for i, (n, _) in enumerate(states[:-1]):
        for q in range(n+1):
            if int(cells[flash(i, q)]) != int(q == n and states[i+1].carry == 2):
                raise ArithmeticError(("wrong flash", i, q, n))
    visits = []
    for j in range(rounds):
        i = 4*j
        n, _ = states[i]
        x, y, z = (bit(t, j) for t in (u, v, w))
        emitted = int(cells[gate(i, 0, 3)])
        product = int(cells[gate(i, 0, 4)])
        first = int(cells[flash(i+1, 0)])
        m = n + (x & y & z)
        if (states[i] != State(n, 0) or states[i+1] != State(n, x & y)
                or states[i+2].pulses != m or (states[i+2].carry == 2) != bool(x & y & z)
                or states[i+4] != State(m, 0) or int(cells[monitor(i)]) != int(n > 0)
                or emitted != int(n > 0 or x ^ y) or product != int(n == 0 and x & y)
                or int(cells[gate(i, n, 4)]) != x & y
                or first != int(n == 0 and x & y & z)
                or (j < min(u.width, v.width) and int(cells[gate(i+1, 0, 2)]) != first)):
            raise ArithmeticError(("invalid operation", j, states[i:i+5]))
        visits.append(Cycle(n, emitted, product, first, states[i+4].pulses))
    return name, visits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("avx512", "avx2", "auto", "python"),
                        default="auto")
    ones = Copies(2, Lit("1"))
    print(*replay(ones, ones, ones, 2, parser.parse_args().backend))
