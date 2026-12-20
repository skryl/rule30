"""Replay zero-conditioned assignments and shifts on an unedited Rule 30 row.

An instruction is a signed shift or the pair (value if zero, value otherwise).
A shift of -1 requires a positive input. The compiler never evaluates those
predicates. It writes the same program for every possible counter outcome.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_fifteen import masks
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_beat_return import (
    HISTORY, _Compiler, pack,
)
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_trio import (
    HEAD, field, record,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


ECHO = "1000111000111101"
RESET = "110110100110110100000"
BANK = "100100100100100100100100000"
IDLE = field(ECHO+RESET)


def widths(n):
    """Ordinary ticks and right-moving rays per instruction."""
    return 2016+1392*n, 2972+2080*n


def _template(n, op):
    if isinstance(op, int):
        test, u, v = False, 0, op+1
    else:
        test, (u, v) = True, op
    if min(u, v) < 0 or u+v > n:
        raise ValueError("instruction outside the common capacity")
    quiet = "0"*8
    return test, quiet*(n-u-v)+"1"+quiet*u+"011"+quiet*v+"01"


def _steady(depth):
    copies = ((1 << depth)-1) // 4095
    return tuple(plane*copies for plane in masks(HISTORY))


def _passive(builder, bits, k=0):
    """Skip the inverse sweep when every history layer is already Q."""
    if builder.planes != _steady(builder.depth):
        pack(builder, bits, k)
        return
    builder.word |= int(bits[::-1], 2) << builder.width
    builder.width += len(bits)
    builder.depth += 12*k
    builder.planes = _steady(builder.depth)


def _emit(builder, n, op):
    test, word = _template(n, op)
    _passive(builder, field(ECHO), 18)
    builder.append(0xf8ba8+test, 20, "")
    _passive(builder, field(RESET[1:]), 16)
    _passive(builder, field(BANK), 22)
    material = "".join(record(True, bit) for bit in word)
    _passive(builder, material, 92+116*n)
    _passive(builder, field(RESET), 20)


def origin(i, n, length):
    ticks, rays = widths(n)
    return 370+224*i+rays*length+632*((96*i+240+ticks*length)//12)


def install(i, n, operations):
    if min(i, n) < 0:
        raise ValueError("expected nonnegative count and capacity")
    builder = _Compiler()
    builder.append(HEAD[0], 16, "")
    if i:
        _passive(builder, field("0000")*(4*i), 8*i)
    _passive(builder, field(RESET), 20)
    for op in operations:
        _emit(builder, n, op)
    offset = origin(i, n, len(operations))
    if builder.width+632*(builder.depth//12) != offset:
        raise AssertionError("unexpected plate geometry")
    target = _steady(builder.depth)
    while builder.planes != target and builder.width < offset:
        pack(builder, IDLE)
    if builder.planes != target:
        raise AssertionError("periodic tail failed to synchronize")
    return Row(f"{builder.word:0{builder.width}b}", offset-builder.width+1, IDLE)


@dataclass(frozen=True)
class Reading:
    count: int
    pin: bool


def reference(i, operations):
    out = []
    for op in operations:
        test = not isinstance(op, int)
        out.append(Reading(i, test ^ (i == 0)))
        i = op[int(i > 0)] if test else i+op
        if i < 0:
            raise ValueError("shift of -1 at zero")
    return out+[Reading(i, i == 0)]


def probe(i, n, length, j, r=0):
    """Pin at operation j, or an idle report after the script."""
    ticks, rays = widths(n)
    active, idle = min(j, length), max(0, j-length)
    t = 96*i+240+ticks*active+408*idle+216+48*r
    ray = 370+224*i+rays*active+632*idle+278
    return t, origin(i, n, length)+t-ray, 1


def observe(row, i, n, operations, *, idle=1, backend="auto"):
    """Only r=0 is the raw flag. More samples locate the full count."""
    if idle < 1:
        raise ValueError("at least one terminal report is required")
    length = len(operations)
    grid = [[probe(i, n, length, j, r) for r in range(i+n*min(j, length)+1)]
            for j in range(length+idle)]
    ordered = sorted(key for group in grid for key in group)
    engine, bits = sample(row, ordered, backend)
    actual = dict(zip(ordered, bits, strict=True))
    out = []
    for j, group in enumerate(grid):
        test = j < length and not isinstance(operations[j], int)
        for r, key in enumerate(group):
            if int(actual[key]) != int(test):
                out.append(Reading(r, actual[group[0]] == "1"))
                break
        else:
            raise RuntimeError(f"no marker seen at instruction {j}")
    return engine, out


def _parse(text):
    if "," in text:
        u, v = text.split(",")
        return int(u), int(v)
    return int(text)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("count", type=int)
    parser.add_argument("budget", type=int)
    parser.add_argument("instructions", type=_parse, nargs="*")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    i, n, ops = args.count, args.budget, args.instructions
    row = install(i, n, ops)
    engine, seen = observe(row, i, n, ops, backend=args.backend)
    print("engine", engine, "period", len(row.left), "patch", len(row.data))
    print("step instruction count pin tick site")
    for j, r in enumerate(seen):
        t, x, _ = probe(i, n, len(ops), j)
        print(j, ops[j] if j < len(ops) else "idle", r.count, int(r.pin), t, x)
    if seen != reference(i, ops):
        raise RuntimeError("orbit mismatch")


if __name__ == "__main__":
    main()
