"""Read a physical pulse total and a live ternary carry on the same orbit.

No probe is scheduled using a computed balance. At boundary j we sample
all j+1 possible pulse slots and all corresponding sum positions. A new
pulse is written when the full outgoing carry is two.
"""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_weight as weight
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from . import ternary
from .succinct import Lit, bit

BLOCK = 195134
STEP = 137904
SHIFT = BLOCK - STEP
LEAD = 8912
HEADER = ternary.HEADER
SOURCES = {LEAD+i: k for i, k in ternary.SOURCES.items()}


@cache
def record(symbol):
    return weight.block("?") + ternary.record(symbol) + weight.block("+1")


class State(NamedTuple):
    pulses: int
    carry: int


def marker(j, q, dt):
    tick = 10 + STEP*j + 12*q + dt
    return tick, tick - 35 - BLOCK*j, 1


def gate(j, q, dt):
    tick = 69274 + STEP*j + 12*q + dt
    return tick, tick - 98099 - BLOCK*j, 1


def monitor(j):
    return 202 + STEP*j, -99 - SHIFT*j, 1


def windows(rounds):
    for j in range(rounds+1):
        yield monitor(j)
        for q in range(j+1):
            for t in (2, 3, 4, 6):
                yield marker(j, q, t)
            if j < rounds:
                for t in (2, 3, 4):
                    yield gate(j, q, t)


def read(values, j):
    for q in range(j+1):
        a, b, c, d = (values[marker(j, q, dt)] for dt in (2, 3, 4, 6))
        if (a, b, d) != ("0", "1", "1"):
            return State(q, ternary.carry((a, b, c)))
    raise ArithmeticError(("unterminated pulse train", j))


class Meter(ternary.Stream):
    def at(self, site):
        if site > 0:
            return 0
        if -site < len(HEADER):
            return int(HEADER[-site])
        j, i = divmod(-site-len(HEADER), BLOCK)
        if i in SOURCES:
            return bit(self.tables[SOURCES[i]], j)
        return int(record((0, 0, 0))[i])

    def row(self, limit=None):
        n = max(w.width for w in self.tables)
        if limit is not None:
            n = min(n, limit)
        data = HEADER + "".join(record(self.symbol(j)) for j in range(n))
        return Row(data[::-1], 1-len(data), record((0, 0, 0)))

    def replay(self, rounds, backend="auto"):
        if rounds <= 0:
            raise ValueError("expected a positive number of additions")
        # The last monitor reaches ray 301+BLOCK*rounds. The leading
        # test is identical in every record, including the zero tail.
        probes = sorted(windows(rounds))
        name, raw = sample(self.row(rounds), probes, backend)
        values = dict(zip(probes, raw))
        states = [read(values, j) for j in range(rounds+1)]
        digits = []
        if states[0] != State(0, 0):
            raise ArithmeticError("invalid initial state")
        for j, (q, c) in enumerate(states):
            if int(values[monitor(j)]) != int(q > 0):
                raise ArithmeticError(("wrong fixed monitor", j, q))
            if j < rounds:
                n = c + sum(self.symbol(j))
                for k in range(q+1):
                    observed = tuple(int(values[gate(j, k, dt)]) for dt in (2, 3, 4))
                    expected = (k == q and n % 4 == 0, k < q or n % 2, k == q and n % 4 == 2)
                    if observed != expected:
                        raise ArithmeticError(("wrong masked gate", j, k, observed, expected))
                d = int(values[gate(j, q, 3)])
                r, b = states[j+1]
                if d + 2*b != n or r != q + int(b == 2):
                    raise ArithmeticError(("wrong transition", j, (q, c), d, (r, b)))
                digits.append(d)
        return name, states, digits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("avx512", "avx2", "auto", "python"),
                        default="auto")
    s = Meter((Lit("11100111"),)*3)
    print(*s.replay(8, parser.parse_args().backend))
