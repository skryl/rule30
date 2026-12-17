"""One ordinary Rule 30 tick per command, with a fixed 0011 alarm.

The final detector is sampled at every ordinary tick. The lower control
stream is independent of the live bit transported by the gates.
"""

import argparse
from dataclasses import dataclass

from research.compass_growth.counter_delay.compass_growth_counter_delay import group
from research.compass_growth.counter_seal.compass_growth_counter_seal import back
from research.compass_growth.counter_stop.compass_growth_counter_stop import LEFT, PATTERN
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.two_ray.overview.two_ray import State


OPS = ("incX", "incY", "decX", "decY")
EXAMPLE = (("decX", 0, 1), ("incY", 0, 0), ("decY", 0, 0), ("decY", 0, 1))


def driver(low, high):
    """Pins implementing the two images of a Boolean transition."""
    if low not in (0, 1) or high not in (0, 1):
        raise ValueError("nonbinary image")
    a = 1-high
    return a, low ^ a


def apply(pins, bit):
    a, b = pins
    return a ^ (b | bit)


def site(count, t):
    return 13+105*count-t


def encode(commands, bit):
    """Backward lower-only construction. The incoming bit is appended last."""
    if bit not in (0, 1) or any(a not in (0, 1) or b not in (0, 1) for a, b in commands):
        raise ValueError("nonbinary wire")
    length = site(len(commands), 0)-6
    # Distance d from the incoming bit needs at most d-2 downstream cells.
    depth = length-2*len(commands)
    u = [None]+[48 >> (7-i) & 1 if i <= 7 else PATTERN >> ((25-i) % 143) & 1
                for i in range(1, depth+1)]
    for a, b in reversed(commands):
        u = [None, b]+back(a, b, u)
    return Row("".join(map(str, u[:0:-1]))+str(int(bit)), 6, LEFT)


def combine(length, bits, x, y):
    if length < 1 or min(x, y) < 0:
        raise ValueError("empty table or negative amount")
    return group(length-1)+"".join("1"+b for b in bits)+"0"+group(x)+f"{y:b}"[::-1]


def extract(word, per):
    binary(word)
    groups = []
    at = 0
    for _ in range(3):
        start = at
        while at+1 < len(word) and word[at] == "1":
            at += 2
        if at >= len(word) or word[at] != "0":
            raise ValueError("missing field separator")
        groups.append(word[start+1:at:2])
        at += 1
    k, bits, x = groups
    if not k or not x or at >= len(word):
        raise ValueError("empty field")
    count = int(k[::-1], 2)+1
    if len(bits) != per*count:
        raise ValueError("wrong table length")
    return tuple(bits[i:i+per] for i in range(0, len(bits), per)), int(x[::-1], 2), int(word[at:][::-1], 2)


def pack(table, x, y):
    bits = ""
    for op, normal, zero in table:
        if op not in OPS or normal not in (0, 1) or zero not in (0, 1):
            raise ValueError("invalid command")
        bits += f"{OPS.index(op):02b}"[::-1]+str(int(normal))+str(int(zero))
    return combine(len(table), bits, x, y)


def unpack(word):
    cells, x, y = extract(word, 4)
    table = tuple((OPS[int(c[:2][::-1], 2)], int(c[2]), int(c[3])) for c in cells)
    return table, x, y


def profile(program, count):
    """Compile symbolic register offsets without either input amount."""
    debit = [0, 0]
    credit = [0, 0]
    for i in range(count):
        op = program[i % len(program)][0]
        axis = int(op.endswith("Y"))
        if op.startswith("dec"):
            yield axis, debit[axis] if credit[axis] == 0 else None
            if credit[axis]:
                credit[axis] -= 1
            else:
                debit[axis] += 1
        else:
            yield axis, None
            credit[axis] += 1


def compile_line(table, x, y):
    length = (x+y+len(table)+1)*len(table)
    result = []
    for i, (axis, threshold) in enumerate(profile(table, length)):
        _, normal, zero = table[i % len(table)]
        hit = zero if threshold is not None and (x, y)[axis] <= threshold else normal
        result.append((hit, hit))
    return tuple(result)


@dataclass(frozen=True)
class Trace:
    backend: str
    first: int | None
    values: tuple
    deadline: int


def trace(commands, bit, backend="auto", flip=None):
    count = len(commands)
    if flip is not None and not 0 <= flip <= count:
        raise ValueError("edit outside the line")
    seed = encode(commands, bit)
    deadline = 209*count+26
    edit = (flip, site(count, flip)) if flip is not None else None
    pins = [(t, site(count, t)-2, 3) for t in range(count)]
    socket = (count, site(count, count)-7, 8)
    detector = [(t, -2, 4) for t in range(deadline+1)]
    probes = sorted(pins+[socket]+detector)
    used, raw = sample(seed, probes, backend, flip=edit)
    words = dict(zip(probes, raw))
    values = []
    for i, (a, b) in enumerate(commands):
        if words[pins[i]] != f"{a}{b}{bit}":
            raise AssertionError(("physical gate", i, words[pins[i]], a, b, bit))
        bit ^= int(flip == i)
        values.append(bit)
        bit = apply((a, b), bit)
    if words[socket] != "0000110"+str(bit):
        raise AssertionError(("socket", words[socket], bit))
    bit ^= int(flip == count)
    values.append(bit)
    first = next((w[0] for w in detector if words[w] == "0011"), None)
    if first != (None if bit else deadline):
        raise AssertionError(("stationary alarm", first, bit))
    return Trace(used, first, tuple(values), deadline)


def source(table):
    labels = []
    for i, (op, normal, zero) in enumerate(table):
        q = (i+1) % len(table)
        normal, zero = len(table) if normal else q, len(table) if zero else q
        labels.append((op, normal, zero) if op.startswith("dec") else (op, normal))
    return tuple(labels)+(("halt",),)


def replay(word, backend="auto"):
    table, x, y = unpack(word)
    commands = compile_line(table, x, y)
    trial = trace(commands, 1, backend)
    machine = source(table)
    c = State(0, x, y)
    states = []
    for i, bit in enumerate(trial.values):
        states.append(c)
        if bit != int(c.pc < len(table)):
            raise AssertionError(("source state", i, c, bit))
        c = c.step(machine)
    return trial, tuple(states)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    parser.add_argument("--flip", type=int)
    args = parser.parse_args()
    word = pack(EXAMPLE, args.x, args.y)
    answer, history = replay(word, args.backend)
    print("input", word, "gates", len(history)-1, "first 0011", answer.first)
    for tick, config in enumerate(history):
        print(tick, config, "wire", answer.values[tick])
        if config.pc == len(EXAMPLE):
            break
    if args.flip is not None:
        other = trace(compile_line(*unpack(word)), 1, args.backend, args.flip)
        print("after edit", args.flip, "first 0011", other.first)
