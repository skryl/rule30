"""One Rule 30 trajectory with repeated one- or three-unit transfers.

A completed odd withdrawal changes the next transfer rate. The lower
command stream is compiled without the initial selector or any later
control label. Every decision has a raw zero pin.
"""

import argparse
from dataclasses import dataclass

from research.compass_growth.counter_delay.compass_growth_counter_delay import group
from research.compass_growth.counter_line.compass_growth_counter_line import trace
from research.general.rule30.rule30 import binary
from research.two_ray.overview.two_ray import State


PHASES = ("boot", "send", "add", "more", "close", "turn", "first", "odd", "even",
          "remove", "removePay", "last", "lastPay", "refund", "restore", "finish", "loop")
HALT = 2*len(PHASES)
KEEP = (0, 0)
FLIP = (1, 0)


def label(phase, bit):
    return 2*PHASES.index(phase)+bit


def instruction(q, b):
    def same(op, dest):
        v = label(dest, b)
        return (op, v, v) if op.startswith("dec") else (op, v)

    if q == "boot":
        return "decY", label("boot", 1-b), label("send", b)
    if q == "send":
        return "decX", label("add", b), label("turn", 1-b)
    if q == "add":
        return same("incY", "more")
    if q == "more":
        return same("incY", "close")
    if q == "close":
        return same("incY" if b else "decY", "send")
    if q == "turn":
        return "decX", label("first", 1-b), label("first", 1-b)
    if q in ("first", "odd", "even"):
        empty = {"first": "finish", "odd": "send", "even": "restore"}[q]
        return "decY", label("removePay" if q == "odd" else "remove", b), label(empty, 1-b)
    if q in ("remove", "removePay"):
        return same("decY" if b else "incY", "lastPay" if q == "removePay" else "last")
    if q in ("last", "lastPay"):
        return same("decY", "refund" if q == "lastPay" else "odd")
    if q == "refund":
        return same("incX", "even")
    if q == "restore":
        return "decY", label("send", 1-b), label("send", 1-b)
    if q == "finish":
        return "decY", HALT, HALT if b else label("loop", 1)
    if q == "loop":
        return same("decY", "loop")
    raise ValueError("unknown phase")


MACHINE = tuple(instruction(q, b) for q in PHASES for b in (0, 1))+(("halt",),)


def pack(x, y, bit):
    if bit not in (0, 1) or min(x, y) < 0:
        raise ValueError("expected nonnegative X and Y and a bit")
    return str(int(bit))+group(x)+f"{y:b}"[::-1]


def unpack(word):
    if not binary(word):
        raise ValueError("missing input")
    i = 1
    while i+1 < len(word) and word[i] == "1":
        i += 2
    if i == 1 or i+1 >= len(word) or word[i] != "0":
        raise ValueError("empty amount or missing separator")
    return int(word[2:i:2][::-1], 2), int(word[i+1:][::-1], 2), int(word[0])


@dataclass(frozen=True)
class Leg:
    n: int
    start: int
    peak: int
    empty: int
    end: int


def legs(x, y):
    """Dates of all complete legs, independent of every live label."""
    if min(x, y) < 0:
        raise ValueError("negative counter")
    pos = y+1
    while True:
        peak = pos+4*x+2
        empty = peak+3*x+x//2
        end = empty+(1 if x % 2 else 2)
        yield Leg(x, pos, peak, empty, end)
        if x == 0:
            return
        x //= 2
        pos = end


def script(x, y):
    result = [FLIP]*y+[KEEP]
    for leg in legs(x, y):
        result.extend([KEEP]*(4*leg.n)+[FLIP, FLIP])
        result.extend([KEEP]*(leg.empty-leg.peak)+[FLIP]*(leg.end-leg.empty))
    return tuple(result)


def check_source(x, y, bit, commands, wire, flip=None):
    """Replay ordinary two-counter instructions and compare the measured gate pins."""
    starts = {leg.start for leg in legs(x, y)}
    if flip is not None and flip not in starts:
        raise ValueError("same-register restarts require a transfer start")
    c = State(label("boot", bit), x, y)
    states = []
    for t, (physical, high) in enumerate(commands):
        if t == flip:
            c = c._replace(pc=c.pc ^ 1)
        if c.pc == HALT or c.pc % 2 != wire[t]:
            raise AssertionError(("live PC", t, c, wire[t]))
        states.append(c)
        op = MACHINE[c.pc][0]
        zero = (op == "decX" and c.x == 0) or (op == "decY" and c.y == 0)
        if high or physical != (int(zero) ^ int(c.pc // 2 == PHASES.index("boot"))):
            raise AssertionError(("gate", t, c, op, physical))
        c = c.step(MACHINE)
    states.append(c)
    if c != State(label("loop", 1) if wire[-1] else HALT, 0, 0):
        raise AssertionError(("endpoint", c))
    if wire[-1] != (bit ^ (y % 2) ^ (x.bit_count() % 2) ^ int(flip is not None)):
        raise AssertionError(("parity", wire[-1]))
    return tuple(states)


def replay(word, backend="auto", flip=None):
    x, y, bit = unpack(word)
    if flip is not None and not any(flip == g.start for g in legs(x, y)):
        raise ValueError("same-register restarts require a transfer start")
    commands = script(x, y)
    trial = trace(commands, bit, backend, flip)
    return trial, check_source(x, y, bit, commands, trial.values, flip)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--bit", default=0, type=int, choices=(0, 1))
    parser.add_argument("--flip", type=int)
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    args = parser.parse_args()
    word = pack(args.x, args.y, args.bit)
    answer, history = replay(word, args.backend, args.flip)
    print("input", word, "ticks", len(history)-1, "first 0011", answer.first)
    for g in legs(args.x, args.y):
        selector = answer.values[g.start]
        print("tick", g.start, "X", g.n, "rate", 1+2*selector,
              "peak Y", history[g.peak].y, "Y empty", g.empty,
              "next bit", answer.values[g.end])
