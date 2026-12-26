"""Two fixed cells see the first header on a periodic test grid.

All five literal plates of a record are synchronous at the record
boundaries. Pairing each computed charge with its complement makes the
time at the selected NAND independent of the two selected bits.
"""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_rim_duet_route as route
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


WIDTH = 36076


class Result(NamedTuple):
    engine: str
    tick: int
    record: int
    p: int
    nand: int
    next_tick: int


@cache
def panel(c):
    word = route.pair.field(route.GATE[int(c)]+route.GATE[1]*28+route.pair.USE*29, 9)
    assert len(word) == WIDTH
    return word


@cache
def entry(pair):
    if len(binary(pair)) != 2:
        raise ValueError("expected two-bit records")
    return "".join(panel(b) for b in (pair[0]+"1"+pair[1]+"10")[::-1])


def board(bits, commands):
    m = len(binary(bits))
    if len(commands) <= m:
        raise ValueError("supply a record for every possible popcount")
    slots = "1"*(272*m)+bits*1577+"0"*(384*m)
    src = route.pair.counter.board(slots)
    memory = ("00",)*(24*m)+tuple(commands)
    west = "".join(entry(p) for p in reversed(memory))+route.selector(0, 0)[-2075:]
    return Row(west+src.data, -1-len(west), entry("00")[::-1], src.right)


def observe(bits, commands, backend="auto"):
    x = board(bits, commands)
    windows = []
    last = 25*len(bits)
    for j in range(5*last+1):
        t = 1470+WIDTH*j
        windows.append((t, -606, 2))
        if j % 5 == 0:
            windows.append((t+573, -796, 1))
            windows.append((t+54600, -18921, 1))
    windows.sort()
    engine, data = sample(x, windows, backend)
    raw = dict(zip(windows, data, strict=True))
    for j in range(5*last+1):
        t = 1470+WIDTH*j
        mark = raw[t, -606, 2]
        if mark != "00":
            break
    else:
        raise AssertionError("no stationary departure on the test grid")
    if j % 5 or mark[0] != "1":
        raise AssertionError((j, mark))
    idx = j//5-24*len(bits)
    p = 1-int(raw[t+573, -796, 1])
    nand = int(raw[t+54600, -18921, 1])
    if idx != bits.count("1"):
        raise AssertionError(idx)
    a, b = map(int, commands[idx])
    if p != a or nand != 1-(a & b):
        raise AssertionError((p, nand, a, b))
    return Result(engine, t, idx, p, nand, t+54600)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("bits")
    p.add_argument("commands", nargs="+")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    print(observe(args.bits, args.commands, args.backend))


if __name__ == "__main__":
    main()
