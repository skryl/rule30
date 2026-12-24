"""Two successive zero tests. The second physically starts a fresh counter.

An eleven-ray fork consumes the modified front. A repeated 713-ray word
leaves a new count at zero or increases it at every visit. The whole input
row, including its periodic exterior, is fixed before Rule 30 evolves.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated import WIDTH, record
from research.bobbin.relay.bobbin_relay_rail_twin_gated_double import (
    PHASE, RAW, alarm, prefix,
)
from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twin_stage import PULSE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PERIOD = 713
FORK = 0xC8


@lru_cache(maxsize=8)
def supply(bias):
    """Prepare the western word up to its exact 713-ray periodic exterior."""
    if bias < 0:
        raise ValueError("invalid displacement")
    compiler = _Compiler()
    compiler.append(0, 0, PULSE*(19+bias) + PHASE)
    compiler.append(record("10", prepared=False), WIDTH, PULSE*91)
    compiler.append(FORK, 11, "")
    tail = compiler.period()
    return compiler.word, compiler.width, tail


def launch(a, b, k, m, depth, bias):
    data, n = prefix(a, b, k, m, depth)
    word, size, tail = supply(bias)
    data |= RAW << (n+130) | word << (n+407)
    return Row(f"{data:0{n+407+size}b}", 1-size, tail)


def pair(a, b, k, bias):
    return launch(a, b, k, 0, 22*k+10, bias)


def exact(size, i, j):
    if not (0 <= i <= size and 0 <= j <= size):
        raise ValueError("indices outside square")
    bias = 15498*size + 67
    return launch(0, 1, 50*(i+j), 41*(2*size-i-j),
                  2460*size + 10 - 80*i - 81*j, bias), bias


def probe(bias, m):
    if bias < 0 or m < 1:
        raise ValueError("expected nonnegative displacement and positive index")
    return 1678 + 15*bias + 495*m, 15*bias - 290 - 218*m


class Reading(NamedTuple):
    rear_bit: int
    debit: int
    modified: int | None
    contact: str | None
    growth: tuple[tuple[int, int], ...]
    signal: str


def observe(row, bias, bound, length, *, backend="auto"):
    """Only forward samples. Stop interpreting at a failed first debit."""
    if bias < 0 or bound < 0 or length < 1:
        raise ValueError("invalid displacement, bound or number of visits")
    debit = (*alarm(0, bias), 1)
    t0 = 1678 + 15*bias
    contact = t0+1, 15*bias-280, 2
    pin = 0, 279, 1

    def old(r):
        t = t0 + 15*r
        return t, t-1957, 1

    def new(m, r, mark=0):
        t = t0 + 495*m + 15*r + 5*mark
        return t, t-1968-PERIOD*m+mark, 1

    queries = sorted([pin, debit, contact] + [old(r) for r in range(bound+1)]
                     + [new(m, r, mark) for m in range(length+1)
                        for r in range(m+1) for mark in (0, 1)])
    engine, data = sample(row, queries, backend)
    seen = dict(zip(queries, data))
    rear = int(seen[pin])
    if seen[debit] == "0":
        return engine, Reading(rear, 0, None, None, (), "")
    modified = next((r for r in range(bound+1) if seen[old(r)] == "0"), None)
    if modified is None:
        raise ValueError("increase the bound for the modified count")
    growth = []
    for m in range(length+1):
        for r in range(m+1):
            if seen[new(m, r)] == "0":
                growth.append((r, int(seen[new(m, r, 1)])))
                break
        else:
            raise ValueError("missing new terminal")
    signal = "".join(seen[(*probe(bias, m), 1)] for m in range(1, length+1))
    return engine, Reading(rear, 1, modified, seen[contact], tuple(growth), signal)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("--length", type=int, default=4)
    args = parser.parse_args()
    print(observe(pair(0, args.b, 1, 220), 220, 2, args.length))


if __name__ == "__main__":
    main()
