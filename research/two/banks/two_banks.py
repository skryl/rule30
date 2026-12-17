"""An X write supplies the next Y address. R reads each Y write."""
from argparse import ArgumentParser
from itertools import product
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PERIOD = 4096


class Variant(NamedTuple):
    bits: int
    lag: int
    mask: int
    carry: int


COMPACT = Variant(0x936e0981, 2760, 0xa3, 0x057f364c)
DIRECT = Variant(0xe3e2d4aba52, 3404, 0, 0x87dbc995)


class State(NamedTuple):
    clock: int
    x0: int
    x1: int
    y0: int
    y1: int
    r: int

    def word(self, code):
        return f"{self.r}{self.y0}{self.y1}{self.x0}{self.x1}{self.clock}" + f"{code.bits:b}"[::-1]

    def target(self):
        return self.x0 if self.clock else self.x1

    def cycle(self, code):
        h = self.target()
        k = self.clock + 2*self.x1 + 4*self.x0 + 8*self.y1 + 16*self.y0
        return State(1-self.clock, self.x0 ^ (1-self.clock), self.x1 ^ self.clock,
                     self.y0 ^ (1-h), self.y1 ^ h, self.r ^ ((code.carry >> k) & 1))

    def read(self, code):
        h = self.x1 if self.clock else self.x0
        k = self.clock + 2*self.x1 + 4*self.x0
        return self.r ^ ((code.mask >> k) & 1) ^ (self.y1 if h else self.y0)


def run(state, rounds=4, code=DIRECT, backend="auto"):
    """Simulate the unedited row with no restarts."""
    if rounds < 1 or any(x not in (0, 1) for x in state):
        raise ValueError("expected a positive round count and six bits")
    word = state.word(code)
    times = [n*PERIOD for n in range(1, rounds+1)]
    samples = [(0, 0, len(word))]
    for t in times:
        samples += [(t, t, len(word)), (t+code.lag, t+code.lag, 1)]
    engine, rows = sample(Row(word), samples, backend)
    assert rows[0] == word
    for n, t in enumerate(times):
        x, y = state.clock, state.target()
        state = state.cycle(code)
        assert rows[2*n+1] == state.word(code)
        assert int(rows[2*n+2]) == state.read(code)
        yield engine, t, x, y, state, state.read(code)


def check(code):
    """One packed bit per initial state. Flip only one site at tick 4096."""
    states = [State(*v) for v in product((0, 1), repeat=6)]

    def pack(words):
        return int("".join(map("".join, zip(*words)))[::-1], 2)

    def advance(row, t):
        for _ in range(t):
            row ^= (row >> 64) | (row >> 128)
        return row

    all_lanes = (1 << 64)-1
    current = advance(pack([s.word(code) for s in states]), PERIOD)
    right = [s.cycle(code) for s in states]
    assert current == pack([s.word(code) for s in right])
    normal = advance(current, PERIOD)
    output = advance(current, code.lag)
    assert output & all_lanes == sum(s.read(code) << i for i, s in enumerate(right))
    for j in (0, 1):
        # X[j] only redirects the Y write when X[j] was just written.
        other = advance(current ^ (all_lanes << (64*(3+j))), PERIOD)
        wanted = sum((s.clock == j) << i for i, s in enumerate(states))
        for k in (1, 2):
            assert (other ^ normal) >> (64*k) & all_lanes == wanted
        # Y[j] only affects R when Y[j] was just written.
        changed = advance(current ^ (all_lanes << (64*(1+j))), code.lag)
        assert (output ^ changed) & all_lanes == sum((s.target() == j) << i for i, s in enumerate(states))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("bits", nargs="?", default="000000", help="S X0 X1 Y0 Y1 R")
    p.add_argument("--compact", action="store_true")
    p.add_argument("--rounds", type=int, default=4)
    p.add_argument("--check", action="store_true")
    args = p.parse_args()
    if args.check:
        for code in (COMPACT, DIRECT):
            check(code)
        print("Both programs passed all 128 starts and 512 individual edits.")
    else:
        if args.rounds < 1 or len(args.bits) != 6 or set(args.bits)-set("01"):
            p.error("supply six input bits and a positive round count")
        code = COMPACT if args.compact else DIRECT
        print("    tick  writes  X  Y  R   read tick  R")
        for engine, t, a, b, s, read in run(State(*map(int, args.bits)), args.rounds, code):
            print(f"{t:8}  X{a} Y{b}   {s.x0}{s.x1} {s.y0}{s.y1} {s.r}   {t+code.lag:9}  {read}")
