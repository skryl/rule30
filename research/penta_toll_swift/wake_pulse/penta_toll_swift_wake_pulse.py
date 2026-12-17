"""Controlled toggles and a four-cell alarm on a fixed logarithmic path."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from typing import NamedTuple

from research.penta_toll_swift.wake_adder.penta_toll_swift_wake_adder import packed
from research.penta_toll_swift.wake_third.penta_toll_swift_wake_third import (
    J, bit, direct, strip, west,
)


SITES = (91, 114, J)


class Gate(NamedTuple):
    offset: int
    inputs: tuple
    pulse: int
    copies: tuple
    output: int


class Visit(NamedTuple):
    level: int
    offset: int
    before: int
    raw: str
    altered: str


class Replay(NamedTuple):
    polarity: tuple
    gates: tuple
    visits: tuple


def path(t):
    if t < 0:
        raise ValueError("negative tick")
    return max(0, t.bit_length()-1)-t


def alarm(w, z, stored, reference):
    return bool(w and not z and stored != reference)


def evaluate(signs, a, b):
    u, v, w = signs
    return ((a ^ u) & (b ^ v)) ^ w


def samples(b, c, e):
    """Read the first three stores in canonical time after the settling bound."""
    if any(v not in (0, 1) for v in (b, c, e)):
        raise ValueError("binary digits required")
    shift = 610+5*(b+2*c)
    prefix = packed(b, c, 0, shift+20)
    upper = strip(e)

    def cell(t, j):
        if 0 <= j < 117:
            return (prefix[shift+t % 20] >> j) & 1
        if J-110 <= j < J-2:
            return bit(west()[j-(J-110)], t)
        if J-2 <= j <= J+3:
            return (upper[80+t % 40] >> (j-J+2)) & 1
        raise ValueError("column outside the three certified strips")
    return cell


def gate(cell, t, offset):
    controls = tuple(cell(t, j) for j in SITES)
    copies = tuple(cell(t+1, j+2) for j in SITES[:2])
    pulse = cell(t, J-2)
    output = cell(t+1, J)
    if cell(t, J-1) or copies != tuple(1-a for a in controls[:2]) or output != pulse ^ controls[2]:
        raise RuntimeError("raw gate operation failed")
    return Gate(offset, controls, pulse, copies, output)


def truth_table(cell, start):
    for k in range(5):
        if sum(cell(start+k+5*m, J-2) for m in range(4)) % 2:
            break
    else:
        raise RuntimeError("no odd four-pulse phase")
    rows = tuple(gate(cell, start+k+5*m, k+5*m) for m in range(8))
    if len({r.inputs for r in rows}) != 8:
        raise RuntimeError("incomplete triple")
    polarities = [p for p in product(range(2), repeat=3)
                  if all(evaluate(p, *r.inputs[:2]) == r.pulse for r in rows)]
    if len(polarities) != 1:
        raise RuntimeError("ambiguous controlled toggle")
    return polarities[0], rows


def visit(cell, start, i, v):
    """Evolve the isolated comparison from its one altered input cell."""
    j = SITES[i]
    gap = 5 << i
    offset = next(k for k in range(2*gap)
                  if cell(start+k, j-2) and cell(start+k, j) == v)
    t = start+offset
    test = 4*v
    actual = []
    other = []
    for u in range((i+6)*gap+1):
        def read(delta):
            return cell(t+u, j+delta)
        if u >= 2 and (test >> 2) != (read(0) ^ v):
            raise RuntimeError("stored causal difference failed")
        if u % gap == 0:
            ordinary = alarm(read(-2), read(-1), read(0), read(-8))
            changed = alarm(test & 1, (test >> 1) & 1, test >> 2, read(-8))
            if actual and ordinary == actual[-1]:
                raise RuntimeError("the qualified return did not alternate")
            if u >= 2*gap and (changed ^ ordinary) != v:
                raise RuntimeError("incorrect detector response to one suppressed pulse")
            actual.append(ordinary)
            other.append(changed)
        x = (test << 2) | (read(-3) << 1) | read(-4)
        test = (x ^ ((x >> 1) | (x >> 2))) & 7

    def digits(bits):
        return ''.join(str(int(b)) for b in bits)
    return Visit(i, offset, v, digits(actual), digits(other))


def replay(b, c, e, d=0):
    if d < 0:
        raise ValueError("nonnegative spatial shift required")
    cell = samples(b, c, e)
    # Each epoch starts at 2**(d+j). Only its phase is needed here.
    start = [pow(2, j+d, 40)-610-5*(b+2*c) for j in SITES]
    signs, rows = truth_table(cell, start[-1])
    visits = tuple(visit(cell, start[i], i, v) for i, v in product(range(3), range(2)))
    return Replay(signs, rows, visits)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bits", choices=("00", "10", "01", "11"), default="11")
    parser.add_argument("--shift", type=int, default=0)
    options = parser.add_mutually_exclusive_group()
    options.add_argument("--phase", type=int, choices=(0, 1), help="consider just this upper phase")
    options.add_argument("--from-run", type=Path, help="use measured phases from the direct countdown replay")
    args = parser.parse_args()
    b, c = map(int, args.bits)
    try:
        phases = range(2) if args.phase is None else (args.phase,)
        if args.from_run:
            phases = (direct(args.from_run.read_text())[b, c],)
        for e in phases:
            result = replay(b, c, e, args.shift)
            print("BCE", f"{b}{c}{e}", "    Polarities", result.polarity)
            print("Offset   Inputs   Drive   Copies   Target")
            for r in result.gates:
                print(f"{r.offset:6}   {''.join(map(str, r.inputs))}        {r.pulse}   "
                      f"{''.join(map(str, r.copies))}       {r.output}")
            print("Level   Pulse offset   Old bit   Ordinary    Suppressed")
            for v in result.visits:
                print(f"{v.level:5}   {v.offset:12}   {v.before:7}   {v.raw:10}  {v.altered}")
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
