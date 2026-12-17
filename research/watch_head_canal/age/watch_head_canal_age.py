"""Decode known Queue boundaries from elapsed strobe count alone.

This arithmetic diagnostic checks timing. Its output never controls an orbit.
"""

from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import Program


def decode(age):
    if age < 0:
        raise ValueError("negative age")
    k, bits = 0, []
    while age & 1:
        age, d = divmod(age, 8)
        if d != 7:
            if k != len(bits) or d == 5:
                raise ValueError("invalid consumed prefix")
            bits.append("1" if d == 1 else "0")
        k += 1
    return k, "".join(bits)


def inspect(program, word, limit):
    initial = launch(0, word)
    for i, (phase, tape) in enumerate(program.states(word, limit)):
        age = launch(3*i, tape)-initial
        if decode(age) != (i, word[:i]):
            raise AssertionError(("decoded prefix", age))
        if (age >> (3*i) & 7 == 6) != (i >= len(word) and tape.startswith("1")):
            raise AssertionError(("wrong generated flag", age))
        yield i, age, phase, tape
        if not tape:
            return


def pair(k):
    if k < 1:
        raise ValueError("expected at least one previous miss")
    program = Program(("0", "1"))
    heads = []
    for b in "01":
        word = "10"*k+"1"+b
        rows = list(inspect(program, word, 2*k+1))
        if rows[-1][2:] != (1, b+"0"*(k+1)):
            raise AssertionError("wrong head")
        heads.append(tuple(t for _, t, _, _ in rows))
    if heads[0] != heads[1]:
        raise AssertionError("different prior command times")
    return heads[0]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("misses", type=int, nargs="?", default=3)
    times = pair(parser.parse_args().misses)
    for t in times:
        print(t, oct(t), decode(t))
