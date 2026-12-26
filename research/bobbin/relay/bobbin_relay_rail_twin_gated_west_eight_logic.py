"""Conditional gates that use live cells of a WestEight instruction cycle.

The cyclic west is generated only as far as the finite observation cone.
The sampled dynamics use a single launch with no post-launch changes.
"""

import argparse
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from .bobbin_relay_rail_twin_gated_west_eight_command import inverse, token, transfer

MUX = (3, 4, 6)
CLOCK = (3, 4, 6, 6, 7, 5)
RETURN = (3, 4, 6, 6, 3, 5)


@lru_cache(maxsize=16)
def prefix(code, length):
    """Simultaneously extend the fixed infinite controller in all phases."""
    if not code or length < 9:
        raise ValueError("expected a nonempty cycle and at least nine cells")
    state = tuple(map(token, code))
    rows = [bytearray(format(v, "09b"), "ascii") for v in state]
    inv = inverse()
    for _ in range(9, length):
        state = tuple(((s << 1) & 65535) | (inv[s] ^ ((nxt >> 8) & 1))
                      for s, nxt in zip(state, state[1:] + state[:1]))
        for row, s in zip(rows, state):
            row.append(48 + (s & 1))
    return tuple(row.decode() for row in rows)


def replay(code, word, turns, backend="auto"):
    """Compare the entire growing register to a direct Rule 30 replay."""
    if word < 0 or turns < 0:
        raise ValueError("negative data or time")
    code = tuple(code)
    width = 17
    west = prefix(code, 9*turns + width)
    row = Row(west[0][::-1] + bin(word)[2:][::-1], -len(west[0]))
    windows = [(8*t, -t-width, width + word.bit_length() + 9*t + 16)
               for t in range(turns+1)]
    name, samples = sample(row, windows, backend)
    words = []
    current = word
    for t, raw in enumerate(samples):
        phase = t % len(code)
        if raw[:width] != west[phase][:width][::-1]:
            raise ArithmeticError(("western state", t))
        value = int(raw[width:][::-1], 2)
        if value != current or value.bit_length() != word.bit_length() + 9*t:
            raise ArithmeticError(("register", t))
        words.append(value)
        current = transfer(code[phase], value)
    return name, words


def image(source, op):
    """Permit all possible unseen incoming cells, including unreachable ones."""
    return {transfer(op, v | (tail << 8)) & 255
            for v in source for tail in range(128)}


def bit(x, i):
    return (x >> i) & 1


def choose(w):
    return bit(w, 4) if bit(w, 6) else 1-bit(w, 0)


def action(w):
    if bit(w, 2):
        return 1-(bit(w, 0) & bit(w, 5))
    if bit(w, 0):
        return 1-bit(w, 3)
    return (1-bit(w, 7)) | bit(w, 3) | bit(w, 5)


def masks():
    """Regenerate the transition masks in LogicGate and LogicEnable."""
    a = image(range(256), 3)
    b = image(a, 4)
    c = image(b, 6)
    d = {v for v in b if v & 17 == 17}
    e = image(d, 6)
    for states, rule in ((b, choose), (c, action)):
        for v in states:
            if transfer(6, v) & 1 != rule(v):
                raise ArithmeticError(("conditional action", v))
    if any(not bit(v, 2) for v in e):
        raise ArithmeticError("enable")
    return tuple(sum(1 << v for v in states) for states in (a, b, c, d, e))


def mux_word(a, b, c, tail=0):
    return 58640 + 5*a + 576*b + 32*c + (tail << 21)


def nand_word(c, d, tail=0):
    return 3285 + 32*c + 4096*d + (tail << 29)


def return_word(c, d, e, tail=0):
    return 0x9baca4d5 + (c << 5) + (d << 11) + (e << 35) + (tail << 63)


def check_return(c, d, e, tail=0, backend="auto"):
    """The first NAND output controls the next cycle's multiplexer."""
    name, w = replay(RETURN, return_word(c, d, e, tail), 12, backend)
    z = 1-(c & d)
    if (w[2] & 17, bit(w[2], 6), w[3] & 1, bit(w[3], 5), w[4] & 1) != (17, c, c, d, z):
        raise ArithmeticError("input wiring")
    # A Boolean truth-table check of a four-command function. Neither
    # assignment is passed into the ongoing physical simulation.
    for arg in (0, 1):
        v = (w[4] & ~1) | arg
        for op in (3, 5, 3, 4):
            v = transfer(op, v)
        if (v & 1, bit(v, 6), bit(v, 4)) != (1-arg, 1-arg, (1-arg) & c & d & (1-e)):
            raise ArithmeticError("control function")
    if (bit(w[8], 6), w[9] & 1) != (1-z, 1-(c & d & e)):
        raise ArithmeticError("returned branch")
    return name, w


def four_word(c, d, e, f, tail=0):
    return 0x124998664d5 + (c << 5) + (d << 11) + (e << 29) + (f << 52) + (tail << 113)


def check_four(c, d, e, f, tail=0, backend="auto"):
    """Three rounds, one wire per input, with arbitrary higher data."""
    name, w = replay(RETURN, four_word(c, d, e, f, tail), 18, backend)
    a = c & d
    b = a & e
    observed = (w[4] & 1, bit(w[8], 6), w[9] & 1, w[10] & 1,
                bit(w[14], 6), bit(w[15], 2), w[16] & 1)
    if observed != (1-a, a, 1-b, b, b, 1-b, 1-(b & f)):
        raise ArithmeticError(("cascade", observed))
    for arg in (0, 1):
        v = (w[10] & ~1) | arg
        for op in (3, 5, 3, 4, 6, 6):
            v = transfer(op, v)
        if v & 1 != ((1-arg) | (b & (1-f))):
            raise ArithmeticError("second return function")
    return name, w


def fifth_word(c, d, e, f, g, tail=0):
    return (0x1fce18998664d5 + (c << 5) + (d << 11) + (e << 29) + (f << 38)
            + (g << 63) + (tail << 155))


def check_fifth(c, d, e, f, g, tail=0, backend="auto"):
    """Compare fourth-round use of a fifth independent launch cell."""
    name, w = replay(RETURN, fifth_word(c, d, e, f, g, tail), 24, backend)
    b = c & d & e
    observed = tuple(w[t] & 1 for t in (4, 10, 16, 22))
    if observed != (1-(c & d), b, 1-(b & f), b & (1-(f & g))):
        raise ArithmeticError(("four rounds", observed))
    if b & f:
        for arg in (0, 1):
            v = (w[16] & ~1) | arg
            for op in (3, 5, 3, 4, 6, 6):
                v = transfer(op, v)
            if v & 1 != (arg | (1-g)):
                raise ArithmeticError("third return function")
    return name, w


def check_cycle(cycles, backend):
    name, w = replay(CLOCK, 0, 6*cycles, backend)
    muxes = set()
    modes = set()
    for k in range(1, cycles):
        x, y, z = w[6*k+2:6*k+5]
        if y & 1 != choose(x) or z & 1 != action(y):
            raise ArithmeticError(("live feedback", k))
        muxes.add((x & 1, bit(x, 4), bit(x, 6)))
        modes.add((y & 1, bit(y, 5), bit(y, 2)))
    if cycles >= 27 and (len(muxes), len(modes)) != (8, 8):
        raise ArithmeticError("missing assignments")
    if cycles >= 61 and (w[87] & 255, w[363] & 255, w[88] & 1, w[364] & 1) != (183, 182, 0, 1):
        raise ArithmeticError("isolated return")
    return name, len(muxes), len(modes), w[-1].bit_length()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--deep", action="store_true")
    opt = parser.parse_args()
    print("prefix masks", *(hex(m) for m in masks()))
    print("engine, mux inputs, next gate inputs, final bits",
          *check_cycle(256 if opt.deep else 61, opt.backend))
    for a, b, c in product(range(2), repeat=3):
        _, w = replay(CLOCK, mux_word(a, b, c), 4, opt.backend)
        if (w[2] & 1, bit(w[2], 4), bit(w[2], 6)) != (a, b, c):
            raise ArithmeticError("positive mux inputs")
        engine, v = check_return(a, b, c, backend=opt.backend)
        print(engine, "inputs", a, b, c, "NAND, selector, answer",
              v[4] & 1, bit(v[8], 6), v[9] & 1)
    for c, d, e, f in product(range(2), repeat=4):
        check_four(c, d, e, f, backend=opt.backend)
    print("verified all 16 four-site launches")
    for c, d, e, f, g in product(range(2), repeat=5):
        check_fifth(c, d, e, f, g, backend=opt.backend)
    print("verified all 32 five-site launches")


if __name__ == "__main__":
    main()
