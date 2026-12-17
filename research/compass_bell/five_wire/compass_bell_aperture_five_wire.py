"""Check signed literal spacing for five-state Rule 30 instructions."""

from dataclasses import dataclass
from itertools import product

from research.compass_bell.five.compass_bell_aperture_five import (
    ACT, BLOCK, STABLE, TEXT, WALL, WORDS, _back, commands, crossing,
    left_cone, outward, pieces, sample,
)
from research.general.rule30.rule30 import Row


def schedule(n):
    time = width = 0
    yield time, width
    for _ in range(n):
        d = 8*(time//12+1)
        time += 30*d+4080
        width += 12*d+1536
        yield time, width


def separated(program, *, guard=True):
    """Emit the cone for the full alarm or just for the final moving word."""
    visits = tuple(schedule(len(program)))
    total, travel = visits[-1]
    blocks = 2*((total+2)//3)+2 if guard else 0
    origin = 12*blocks+travel
    horizon = total+30*blocks+(90 if guard else 0)
    size = origin+horizon+1
    if guard:
        base = left_cone(commands(blocks-2, ""), size)
        left = (outward(BLOCK, 12)*blocks+base)[:size]
    else:
        left = bytes(size)
    for op, (t, _) in zip(program, reversed(visits[:-1])):
        parts = (crossing(8*(t//12+1)), *pieces(op))
        for head, pulses in reversed(parts):
            left = (head+_back(left, pulses))[:size]
    data = left[::-1].translate(TEXT).decode()+f"{WORDS[0]:0112b}"[::-1]
    return Row(data, -horizon, WALL.translate(TEXT).decode(), "0")


@dataclass(frozen=True)
class Observation:
    states: tuple
    first: int | None


def read(program, row, guard=True, backend="auto"):
    visits = tuple(schedule(len(program)))
    origin = row.start+len(row.data)-113
    windows = [(t, origin+1-w, 112) for t, w in visits]
    through = -row.start
    if guard:
        windows += [(t, 0, 2) for t in range(through+1)]
        windows += [(through, 1, 13)]
    windows.sort()
    _, data = sample(row, windows, backend)
    first = None
    states = []
    for (t, _, width), s in zip(windows, data):
        if width == 2:
            if first is None and s == "01":
                first = t
        elif width == 13:
            if first is None and int(s[::-1], 2) not in STABLE:
                raise AssertionError("uncertified silence")
        else:
            expect = ACT[program[-len(states)]][states[-1]] if states else 0
            if int(s[::-1], 2) != WORDS[expect]:
                raise AssertionError(("wrong register at", t))
            states.append(expect)
    if guard:
        expected = through-59 if WORDS[states[-1]] & 8 else None
        if expected != first:
            raise AssertionError((first, expected))
    return Observation(tuple(states), first)


def wiring(n, *, guard=True, backend="auto", verbose=False):
    """Use one independent bit for every instruction in a program of B/C tests."""
    rows = {}
    for key in product("BC", repeat=n):
        program = "".join(key)
        row = separated(program, guard=guard)
        rows[program] = row.data
        observation = read(program, row, guard, backend)
        if verbose:
            print(program, observation, flush=True)
    allowed = {tuple(bits): "constant" for bits in ([0]*len(rows), [1]*len(rows))}
    for i in range(n):
        for b in range(2):
            allowed[tuple(int(p[i] == "C") ^ b for p in rows)] = (i, b)
    counts = {}
    for j, entries in enumerate(zip(*rows.values())):
        vector = tuple(map(int, entries))
        if vector not in allowed:
            raise AssertionError((j, vector))
        wire = allowed[vector]
        counts[wire] = counts.get(wire, 0)+1
    return counts


if __name__ == "__main__":
    print(wiring(1, verbose=True))
    print(wiring(2, guard=False, verbose=True))
