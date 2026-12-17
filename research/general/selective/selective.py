"""Two independently initialized memory cells with selective write and read."""
from research import REPO_ROOT
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import re
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row

WIDTH = 45
SOURCE = REPO_ROOT.joinpath("Rule30") / "Address.lean"


class Program(NamedTuple):
    bits: int
    period: int
    lag: int
    polarity: int
    accumulator: int


PROGRAMS = tuple(Program(*(int(x, 0) for x in row.split(", ")))
                 for row in re.findall(r"^  \| \d+ => ⟨(.*)⟩", SOURCE.read_text(), re.M))
assert len(PROGRAMS) == 16


class State(NamedTuple):
    a: int
    b: int
    addr: int
    zero: int
    one: int
    result: int

    def index(self):
        return self.a + 2*self.b + 4*self.addr + 8*self.one + 16*self.zero

    def line(self, op):
        if not 0 <= op < 16 or not all(x in (0, 1) for x in self):
            raise ValueError("expected one hex digit and six binary inputs")
        return (f"{self.result}{self.zero}{self.one}{self.addr}1{self.b}{self.a}" +
                f"{PROGRAMS[op].bits:038b}"[::-1])

    def target(self, op):
        return self.addr ^ ((op >> (self.index() & 3)) & 1)

    def cycle(self, op):
        return State(self.a, self.b, self.target(op), self.zero ^ (1-self.addr),
                     self.one ^ self.addr, self.result ^ ((PROGRAMS[op].accumulator >> self.index()) & 1))

    def read(self, op):
        mask = self.result ^ ((PROGRAMS[op].polarity >> (self.index() & 7)) & 1)
        return mask ^ (self.one if self.target(op) else self.zero)


def run(op, state, count=4, backend="auto"):
    """Read one moving 45-site window, and a distinct sample at its left end."""
    if count < 1:
        raise ValueError("at least one round is required")
    row = Row(state.line(op))
    _, p, delay, _, _ = PROGRAMS[op]
    windows = [(0, 0, WIDTH)]
    for i in range(1, count+1):
        windows.extend(((p*i, p*i, WIDTH), (p*i+delay, p*i+delay, 1)))
    engine, samples = sample(row, windows, backend)
    assert samples[0] == row.data
    for i in range(1, count+1):
        written = state.cycle(op)
        raw, bit = samples[2*i-1:2*i+1]
        assert raw == written.line(op)
        assert written.target(op) == state.addr and int(bit) == written.read(op)
        yield engine, i*p, state.addr, written, int(bit)
        state = written


def check(op):
    """Check 64 lanes with direct Rule 30 updates and both interventions."""
    cases = [State(*v) for v in product((0, 1), repeat=6)]

    def pack(states):
        return packed("".join(map("".join, zip(*(s.line(op) for s in states)))))

    def evolve(row, duration):
        for _ in range(duration):
            row ^= (row >> 64) | (row >> 128)
        return row

    def results(states):
        return sum(s.read(op) << i for i, s in enumerate(states))

    _, p, delay, _, _ = PROGRAMS[op]
    first = evolve(pack(cases), p)
    written = [s.cycle(op) for s in cases]
    assert first == pack(written)
    ones = (1 << 64)-1
    base = evolve(first, delay) & ones
    assert base == results(written)
    for j in (0, 1):
        # Change one actual memory site at the first round boundary.
        alt = evolve(first ^ (ones << (64*(j+1))), delay) & ones
        assert base ^ alt == sum((s.addr == j) << i for i, s in enumerate(cases))
    # Change the computed selector. Both memories now differ after one step.
    alt = evolve(first ^ (ones << (64*3)), p)
    second = evolve(first, p)
    assert (second ^ alt) >> 64 & ((1 << 128)-1) == (1 << 128)-1


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("op", nargs="?", default="8", type=lambda x: int(x, 16))
    parser.add_argument("inputs", nargs="?", default="110000", help="A B S M0 M1 R")
    parser.add_argument("--rounds", type=int, default=4)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--backend", default="auto", choices=["auto", "scalar", "avx2", "avx512", "python"])
    args = parser.parse_args()
    if args.check:
        for opcode in range(16):
            check(opcode)
        print("Checked all 1,024 cases, both destinations and both memory edits.")
    else:
        if len(args.inputs) != 6 or set(args.inputs)-set("01") or not 0 <= args.op < 16 or args.rounds < 1:
            parser.error("supply a hex digit, six input bits and a positive round count")
        start = State(*map(int, args.inputs))
        print("write tick   target   M0 M1   next   read tick   R")
        for engine, tick, target, out, value in run(args.op, start, args.rounds, args.backend):
            print(f"{tick:10d}   M{target}       {out.zero}  {out.one}     M{out.addr}"
                  f"   {tick+PROGRAMS[args.op].lag:9d}   {value}")
        print(f"Physical replay via {engine}. R includes the output register's prior value and polarity.")
