"""Clocked autonomous register updates with three equal-size opcodes."""

from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_phase import SPAN, layers
from research.hidden_tile.follow.hidden_tile_follow_register import (
    background, install as register,
)
from research.hidden_tile.follow.hidden_tile_follow_rest import layers as rest


WIDTH = 124176
TICKS = 92352
DISPLACEMENT = 31824


def position(n):
    return 1909+TICKS*n, -503-DISPLACEMENT*n


def commands(op):
    if op == "H":
        return "1"*104
    if op in ("0", "1"):
        return "0"*56+"."*255+"10"*5+"1"+op+str(1-int(op))+"1"
    raise ValueError("use H for hold, 0 for write zero, and 1 for write one")


@cache
def slot(op, p):
    out = []
    for cmd in commands(op):
        if cmd == ".":
            out.append(f"{rest()[p]:0246b}"[::-1])
            p = (p+24)%34
        else:
            b = int(cmd)
            out.append(f"{layers(b)[p]:0{SPAN[b]}b}"[::-1])
            p = (p+13)%34
    result = "".join(reversed(out))
    assert len(result) == WIDTH
    return result


def install(a, b, c, program):
    """Each opcode is installed independently of all preceding values and opcodes."""
    head = register(a, b, c)
    blocks = [slot(op, (16+26*i)%34) for i, op in enumerate(program)]
    prefix = "".join(reversed(blocks))+background()[:SPAN[1]][::-1]
    k = len(prefix)%len(background())
    return Row(prefix+head.data, head.start-len(prefix), background()[k:]+background()[:k])


def decode(row, n):
    j = -2931-WIDTH*n
    p = 16+26*n

    def bias(q):
        return (0x196A5A515 >> (q%34)) & 1

    if row[j-360] ^ bias(p):
        return "H"
    return str(row[j-121311] ^ bias(p+6991))


def replay(a, b, c, program, *, backend="auto", flip=None, extra=0):
    if flip is not None and not 0 <= flip <= len(program):
        raise ValueError("flip must identify a register sample")
    row = install(a, b, c, program)
    ticks = [position(n) for n in range(len(program)+1)]
    t, x = ticks[-1]
    ticks.extend((t+1776*i, x-612*i) for i in range(1, extra+1))
    windows = [(155, 0, 1), (375, 0, 1)]+[(t, x, 1) for t, x in ticks]
    name, bits = sample(row, windows, backend, flip=position(flip) if flip is not None else None)
    return name, tuple(map(int, bits[:2])), tuple(map(int, bits[2:]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for key in "abc":
        parser.add_argument(key, type=int, choices=(0, 1))
    parser.add_argument("program", help="one of H, 0, 1 per instruction")
    parser.add_argument("--flip", type=int)
    args = parser.parse_args()
    engine, start, data = replay(args.a, args.b, args.c, args.program, flip=args.flip)
    print(engine, "diagnostic" if args.flip is not None else "ordinary orbit")
    print(f"site 0 at ticks 155 and 375 reads {start[0]} and {start[1]}")
    for i, bit in enumerate(data):
        label = {"H": "hold", "0": "write 0", "1": "write 1"}[args.program[i-1]] if i else "start"
        t, x = position(i)
        suffix = "  flip after reading" if i == args.flip else ""
        print(f"{label:8s}  tick {t:7d}  site {x:7d}  bit {bit}{suffix}")
