"""Replay the modulo-13 opening test and the Drain terminal handoff.

The command dates are exact integers. Production Rule 30 movies are
too long to simulate here. Shorter contact cones use a native runner.
"""
from argparse import ArgumentParser
from itertools import product

from research.compass_bell.overview.compass_bell import Target
from research.copper.prism.copper_prism import reduced
from research.general.drain.drain import Compiler, replay
from research.general.rule30.rule30 import Program, binary, words

CODE = {"0": "010010101000", "1": "100000100000", "*": "010111011000"}


def spell(w):
    return "".join(CODE[b] for b in w)


def age(i, w):
    return ((int(w[::-1] or "0", 2) << 1) + (2 << len(w)) + 3) << i


def program(p, mark):
    if not 0 <= mark < len(p.rules):
        raise ValueError("invalid marked slot")
    out = [""] * (12*len(p.rules))
    for j, word in enumerate(p.rules):
        out[12*j+2] = spell("*" if j == mark else word)
        out[12*j+5] = out[12*j+9] = CODE["*"]
    return Program(tuple(out))


def source(p, mark, w, blocks):
    if blocks < 0:
        raise ValueError("negative block count")
    q = program(p, mark)
    initial = "10" + spell(binary(w))
    half = (sum(map(len, q.rules))+1)//2
    period = 1 << (half.bit_length()+half)
    start = age(0, initial)
    u = w
    calls, armed = [], False
    for i, (phase, tape) in enumerate(q.states(initial, 12*blocks+2)):
        j, d = divmod(i-2, 12)
        if i >= 2 and d == 0:
            if tape != spell(u) or phase != i % len(q.rules):
                raise AssertionError("macro state changed")
        flag = d == 6 and u.startswith("*")
        tick = period*(age(i, tape)-start)
        if flag != (tick > 0 and tick % 13 == 0):
            raise AssertionError("false or missing phase")
        links = 13*(tick+period)
        due = tick+72+129*links
        if flag != (tape.startswith("0") and due % 13 == 7):
            raise AssertionError("wrong first report")
        if flag:
            if not armed or not tape.startswith("011000"):
                raise AssertionError("unsourced flag")
            calls.append(j)
        if i >= 2 and d == 11:
            slot = j % len(p.rules)
            if u.startswith("*"):
                u = u[1:]+"**"
            else:
                if u[0] == "1" and slot == mark:
                    armed = True
                u = u[1:] + (("*" if slot == mark else p.rules[slot]) if u[0] == "1" else "")
    return i+1, tuple(calls)


def terminal(p, mark, w, passes, repeats=8):
    """Replay the exact compiled Drain trailer, then each terminal Chime pop."""
    c = Compiler(Target(p, mark))
    r = replay(c, w, passes)
    if r.terminal is None:
        return None
    n = r.terminal
    q = program(c.program, c.period-1)
    first = 12*n+2
    calls = []
    for i, (_, y) in enumerate(q.states(spell("1"), 12*(repeats+1), first % len(q.rules))):
        j, d = divmod(i, 12)
        if d == 0 and y != spell("*"*j if j else "1"):
            raise AssertionError("trailer growth mismatch")
        if age(i, y) % 13 == 0:
            if not y.startswith("011000"):
                raise AssertionError("non-flag terminal phase")
            calls.append(first+i)
    expected = [12*(n+r)+8 for r in range(1, repeats+1)]
    if calls != expected:
        raise AssertionError("missed a generated contact")
    return n, tuple(calls)


def exhaustive():
    runs = contacts = flags = 0
    for m in (1, 2):
        for rules in product(words(2), repeat=m):
            for mark in range(m):
                for w in words(3):
                    count, calls = source(Program(rules), mark, w, 12)
                    runs += 1
                    contacts += count
                    flags += len(calls)
    return runs, contacts, flags


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--native", help="compiled native/copper_guard_bank.cpp")
    args = parser.parse_args()
    print("runs, openings, flags", exhaustive())
    print("terminal and subsequent commands", terminal(Program(("1", "")), 1, "10", 3))
    for code in CODE.values():
        history = [code[i:i+2] for i in range(7)]
        print("shortened physical sample", reduced("", history, args.native, True))
