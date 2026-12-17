"""Exact Bobbin command dates in the fresh entrance construction.

The calculations here check the source and integer timing formulas.
The corresponding raw Rule 30 light cones are too large for replay.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import header, launch
from research.compass.tally.compass_tally import Board
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, X, count, load, raw, scan
from research.general.rule30.rule30 import binary


P = Board(0, header(SOURCE)).P


@dataclass(frozen=True)
class Bounds:
    n: int
    depth: int
    commands: int
    written: str
    third: int
    echoes: int
    probe: int


def check(bits):
    bits = binary(bits)
    n = len(bits)
    d, echoes = P << (60*n+3), 1 << (15*n)
    if d != 1 << (60*n+77):
        raise AssertionError("program period")
    w = load(bits)
    printed = "".join(X if b == "1" else "0" for b in bits)
    start = 10*n+1
    end = start+len(printed)
    tape = raw(w, end)
    if tape[start] != printed or scan(start, printed) != count(bits):
        raise AssertionError("second sweep")
    if len(tape[end]) > 5*n:
        raise AssertionError("third sweep size")
    ticks = [P*(launch(3*i, v)-launch(0, w)) for i, v in enumerate(tape)]
    if ticks[end] > d:
        raise AssertionError("late third sweep")
    for i, v in enumerate(tape[:end]):
        j = 3*i
        t = ticks[i]+(3*P << j)
        if not ticks[i] < t <= ticks[i+1] or j+1 >= 45*n+3:
            raise AssertionError("sample window")
        if t+(P*echoes << (j+2)) > 2*d:
            raise AssertionError("late repeat")
        if i >= start:
            b = printed[i-start]
            if v[0] != b or tape[i+1] != v[1:]+(SOURCE.rules[i % 5] if b == "1" else ""):
                raise AssertionError("generated command")
    return Bounds(n, d, end, printed, ticks[end], echoes, t)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    print(check(parser.parse_args().bits))
