"""Revisit a stored gate as its answer reaches a second working gate."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_braid.overview.forward_loom_braid import GATES
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary


def record(f, a, b, v=0):
    """The 22 control cells and the nine packet cells in increasing order."""
    return word((GATES[f] ^ v) | ((18+b+256*a) << 22), 31)


def evaluate(f, a, b):
    return f >> (2*a+b) & 1


def first_return(f, a, b):
    """Here the first word has a blank east. Check its full 31-cell return."""
    x = int(record(f, a, b)[::-1], 2)
    y = _evolve(x, 12)
    steps = 1
    while y != x:
        y = _evolve(y, 12)
        steps += 1
    return steps


def validate(f, g, bits):
    if f not in range(16) or g not in range(16) or len(binary(bits)) != 3:
        raise ValueError("supply two opcodes from 0 to 15 and three input bits")
    return map(int, bits)


@lru_cache(maxsize=4)
def board(f=6, g=7, bits="111", backend="auto"):
    """Pad between gates with copies and load the last pin on the final copy."""
    a, b, c = validate(f, g, bits)
    steps = first_return(f, a, b)
    if steps < 2:
        raise ValueError("overlapping records")
    commands = [GATES[f]]+[GATES[12]]*(steps-2)+[GATES[12] ^ c, GATES[g]]
    high = 0
    for q in commands:
        high = _evolve((high << 22) | q, 12)
    target = word(high, 22*len(commands))
    west = preload(target, 12*len(commands), (0,), backend)
    return Row(west+word(18+b+256*a, 9), -len(west)), steps


@dataclass(frozen=True)
class Visit:
    time: int
    origin: int
    opcode: int
    register: int
    pin: int
    answer: int


def replay(f=6, g=7, bits="111", *, replace=None, backend="auto"):
    a, b, c = validate(f, g, bits)
    row, steps = board(f, g, bits, backend)
    time = 12*steps
    chosen = bits[:2] if replace is None else binary(replace)
    if len(chosen) != 2:
        raise ValueError("expected exactly two replacement bits")
    flips = [(time, time+d) for d, u, v in zip((8, 0), bits, chosen) if u != v]
    requests = []
    for k in range(steps+1):
        requests.append((12*k, -10*k-22, 31))
        requests.append((12*k+12, -10*k-10, 9))
    requests.extend(((time, time-22, 31), (time+12, time-10, 9)))
    requests.sort()
    name, values = sample(row, requests, backend=backend, flips=flips)
    cells = dict(zip(requests, values))

    def check(t, j, op, d, p, v, change=None):
        if cells[t, j-22, 31] != record(op, d, p, v):
            raise AssertionError(("input record", t, j))
        if change is not None:
            d, p = map(int, change)
        answer = evaluate(op, d, p)
        if cells[t+12, j-10, 9] != word(18+v+256*answer, 9):
            raise AssertionError(("output packet", t+12, j-10))
        return Visit(t, j, op, d, p, answer)

    initial = check(0, 0, f, a, b, 0)
    for k in range(1, steps):
        check(12*k, -10*k, 12, initial.answer, 0, c if k == steps-1 else 0)
    old = check(time, time, f, a, b, 0, chosen)
    live = check(time, -10*steps, g, initial.answer, c, 0)
    return name, (initial, old, live)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--first", type=int, default=6)
    p.add_argument("--second", type=int, default=7)
    p.add_argument("--bits", default="111")
    p.add_argument("--replace", help="diagnostic old inputs at the second visit")
    args = p.parse_args()
    name, events = replay(args.first, args.second, args.bits, replace=args.replace)
    print(f"{name}, {events[-1].time+12} ordinary ticks")
    print("tick  origin  opcode  inputs  answer  answer site")
    for v in events:
        print(f"{v.time:4}  {v.origin:6}  {v.opcode:6}  {v.register:4}{v.pin}"
              f"  {v.answer:6}  {v.origin-2:11}")


if __name__ == "__main__":
    main()
