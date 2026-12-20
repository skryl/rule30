"""Signed register updates address an independent table on one Rule 30 row."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.grid_revisit import grid_revisit_phase_delay_jump as jump
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow import hidden_tile_follow_tally as tally
from research.hidden_tile.follow import hidden_tile_follow_phase as phase

SCALE = 73
LENGTH = 85


def encode(ops, enables):
    if len(ops) != len(binary(enables)) or any(op not in "HN01" for op in ops):
        raise ValueError("one enable per unary operation required")
    n = len(ops)
    control = "".join("H"*72+op for op in ops)+("1"+"H"*11)*n
    clock = "".join(bit*SCALE for bit in enables)+("0"+"1"*9+"00")*n
    return control, clock


def anchor(n):
    return -6720-tally.WIDTH*LENGTH*n-49113


@cache
def rail():
    return jump._place("0"*22+"10"*10+"1"*8+"0", 35)


def install(a, b, c, ops, enables, entries):
    control, clock = encode(ops, enables)
    source = tally.install(a, b, c, control, clock)
    count = tally.preload(0, len(control))
    program, left = jump._tape(entries)
    read = f"{phase.layers(1)[18]:01194b}"[::-1]
    return Row(program+read+rail()+source.data[2*count:], -1194-len(program), left, "0")


def cell(n, i, balance):
    t, x = tally.mark(SCALE*i, SCALE*balance)
    return t, x-anchor(n)


@dataclass(frozen=True)
class Report:
    engine: str
    register: tuple
    tick: int
    literal: int
    output: int


def replay(a, b, c, ops, enables, entries, *, flip=None, backend="auto", continuous=False):
    x = install(a, b, c, ops, enables, entries)
    n = len(ops)
    if flip is not None and not 0 <= flip <= n:
        raise ValueError("flip must identify a sampled register")
    # The diagnostic edit can be made after any source prefix. Find
    # that raw cell from a prefix replay, without calculating its bit.
    probes = [(*cell(n, i, r), 1) for i in range(n+1) for r in range(-i, i+1)]
    change = None
    if flip is not None:
        earlier = sorted(w for w in probes if w[0] <= cell(n, flip, -flip)[0])
        _, values = sample(x, earlier, backend)
        records = dict(zip(earlier, values, strict=True))
        balance = 0
        for i in range(flip):
            b0 = int(records[cell(n, i, balance)+(1,)])
            balance += (2*b0-1)*int(enables[i])
        change = cell(n, flip, balance)
    dates = [500+9966*k for k in range(17+316*n, 18+318*n)]
    probes.extend((t, -175, 17) for t in dates)
    probes.extend((t+3742, -1416, 1) for t in dates)
    probes.sort()
    engine, values = sample(x, probes, backend, flip=change)
    records = dict(zip(probes, values, strict=True))
    register, balance = [], 0
    for i in range(n+1):
        pos = cell(n, i, balance)
        value = int(records[pos+(1,)])
        register.append((*pos, value))
        if i < n:
            balance += (2*(value ^ (i == flip))-1)*int(enables[i])
    tick = next(t for t in dates if records[t, -175, 17] in jump.MARKS)
    if tick != 500+9966*(17+317*n-balance):
        raise AssertionError("marker date disagrees with live register samples")
    if continuous:
        found = [first(x, word, tick, engine, site=-175, flip=change)[1] for word in jump.MARKS]
        if min(t for t in found if t is not None) != tick:
            raise AssertionError("premature marker")
    return Report(engine, tuple(register), tick, int(records[tick, -175, 17][0]),
                  int(records[tick+3742, -1416, 1]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in "abc":
        parser.add_argument(name, type=int, choices=(0, 1))
    parser.add_argument("ops")
    parser.add_argument("enables")
    parser.add_argument("--entry", action="append", nargs=2, default=[], metavar=("ADDRESS", "BIT_OP"))
    parser.add_argument("--flip", type=int)
    parser.add_argument("--continuous", action="store_true")
    args = parser.parse_args()
    memory = {int(i): v for i, v in args.entry}
    print(replay(args.a, args.b, args.c, args.ops, args.enables, memory, flip=args.flip,
                 continuous=args.continuous))
