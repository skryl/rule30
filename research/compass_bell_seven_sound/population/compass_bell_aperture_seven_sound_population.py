"""Check literal exhaustion, bracket timing and the command around contact.

The variable-tap demo uses actual small Rule 30 trajectories. The full
physical clocks have enormous periods and are proved in Lean.
"""
from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.compass_queue.overview.compass_queue import evolve, launch
from research.general.rule30.rule30 import Program

A = "1000"
D = "00100000"
PROGRAM = Program(("", A, D, "", A, A, "0", ""))


def raw(w):
    if set(w)-set("01"):
        raise ValueError("expected a binary word")
    return "".join("0000"+b+"000" for b in "11"+w)+D


def generated(k):
    return A*k+D


def index(n, d):
    return 8*(n+3)+8*(1 << (d+1))+8*(d+1)+5


def stage(n, k):
    return launch(3*8*(n+3), generated(k))


def delay(n, d):
    return (1 << (3*index(n, d)))-stage(n, 1 << (d+1))


def bracket(k):
    return (k-1).bit_length()-1


def controls(n):
    """One correction bit for every possible miss at this data length."""
    if n < 0:
        raise ValueError("negative length")
    out = []
    for d in range(bracket(n+2)+1):
        j = 3*index(n, d)+2
        for k in range((1 << (d+1))-1, 1 << d, -1):
            value = stage(n, k)+delay(n, d)
            order = (value & -value).bit_length()-1
            bit = j-order-4
            if order != 24*(n+3)+12*k+1 or value >> order & 63 != 63:
                raise AssertionError("unexpected miss rank")
            if bit < 0 or out and out[-1][0] >= bit:
                raise AssertionError("conflicting multiplier bits")
            out.append((bit, j, k))
    return out


class Result(NamedTuple):
    population: int
    bracket: int
    candidate: int
    age: int
    expected: bool
    active: int
    tape: str


def check(w):
    """Use the original table at every command, including at misses."""
    v = raw(w)
    n, k = len(w), w.count("1")+2
    d = bracket(k)
    i = index(n, d)
    path = list(PROGRAM.states(v, i))
    if len(path) != i+1 or path[len(v)] != (0, generated(k)):
        raise AssertionError("incorrect loading or earlier exhaustion")
    expected = k == 1 << (d+1)
    if (path[-1][1] == "") != expected:
        raise AssertionError("classification")
    e = launch(0, v)
    contact = stage(n, k)+delay(n, d)
    age = contact-e
    if expected:
        if contact != 1 << (3*i):
            raise AssertionError("not the actual empty launch")
        j, tape = i, ""
    else:
        j = i
        while launch(3*j, path[j][1]) > contact:
            j -= 1
        p, tape = path[j]
        if (not tape or not tape.startswith(A) or tape != A*(len(tape)//4)
                or p % 4 != 1 or j+len(tape) != i or path[j+1][1] != tape[1:]+A
                or not launch(3*j, tape) < contact < launch(3*j+3, path[j+1][1])):
            raise AssertionError("not inside a generated writer")
        if contact >> (3*len(v)+12*k+1) & 63 != 63:
            raise AssertionError("wrong rejection residue")
    return Result(k, d, i, age, expected, j, tape)


def toy():
    """One multiplier for six target bits across five tap indices."""
    probes = [(4, 3), (7, 20), (7, 6), (10, 56), (9, 10), (11, 12)]
    terms = []
    for j, a in probes:
        bit = j-((a & -a).bit_length()-1)-4
        terms.append((bit, j, a))
    if [b for b, _, _ in terms] != list(range(len(terms))):
        raise AssertionError("toy bit spacing")
    size = 1 << (max(j for j, _ in probes)+1)
    start = 1 << (3*size)
    taps = {j: (evolve(start, 1 << j) ^ start).bit_length()-1 for j, _ in probes}
    x, table = start, {j: [] for j in taps}
    for _ in range(size):
        for j, r in taps.items():
            table[j].append(x >> r & 1)
        x = evolve(x, 1)

    def read(m, j, a):
        return table[j][6929*(1+16*m)*a % (2 << j)]

    result = {}
    for values in product((0, 1), repeat=len(probes)):
        m = 0
        for value, (bit, j, a) in zip(values, terms):
            if value != read(m, j, a):
                m += 1 << bit
        if tuple(read(m, j, a) for j, a in probes) != values:
            raise AssertionError("missed target vector")
        result[values] = m
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("words", nargs="*", default=["000000", "001111", "111111"])
    args = parser.parse_args()
    for w in args.words:
        r = check(w)
        print(w or "empty data", "population", r.population, "candidate", r.candidate,
              "age bits", r.age.bit_length(), "active", r.active,
              "tape", r.tape or "empty")
        print("common control bits", [a for a, _, _ in controls(len(w))])
    print("toy tap vectors", len(toy()))
