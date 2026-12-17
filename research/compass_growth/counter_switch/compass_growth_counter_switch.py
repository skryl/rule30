"""Two live labels per phase of a Rule 30 two-counter controller.

Each physical tick writes the program bit for the next instruction.
The prepared pins depend on the table and the input amounts alone.
"""

import argparse

from research.compass_growth.counter_line.compass_growth_counter_line import combine, driver, extract, profile, trace
from research.two_ray.overview.two_ray import State


OPS = ("decX", "decY", "incY")
PARITY = (("decX", 1, 0, 1), ("decY", 0, 0, 1))


def pack(table, x, y, bit):
    if bit not in (0, 1):
        raise ValueError("nonbinary input state")
    bits = ""
    for op, low, high, empty in table:
        if op not in OPS or any(v not in (0, 1) for v in (low, high, empty)):
            raise ValueError("invalid cell")
        bits += f"{OPS.index(op):02b}"[::-1]+"".join(str(int(v)) for v in (low, high, empty))
    return str(int(bit))+combine(len(table), bits, x, y)


def unpack(word):
    if not word or word[0] not in "01":
        raise ValueError("missing initial label")
    cells, x, y = extract(word[1:], 5)
    table = tuple((OPS[1] if c[0] == "1" else OPS[int(c[1])*2], *map(int, c[2:]))
                  for c in cells)
    return table, x, y, int(word[0])


def schedule(table):
    """Phase zero always tests X, regardless of the supplied action."""
    return (("decX", *table[0][1:]),)+tuple(table[1:])


def compile_line(table, x, y):
    program = schedule(table)
    period = len(program)
    length = (x+y+period+1)*period+1
    result = []
    for i, (axis, threshold) in enumerate(profile(program, length)):
        op, low, high, empty = program[i % period]
        zero = threshold is not None and (x, y)[axis] <= threshold
        result.append(driver(low if op == "decX" and not zero else 0, empty if zero else high))
    return tuple(result)


def source(table):
    """Ordinary two-counter instructions. Labels 2*q and 2*q+1 are both live."""
    labels = []
    for i, (op, low, high, empty) in enumerate(schedule(table)):
        q = 2*((i+1) % len(table))
        if op == "incY":
            labels.extend(((op, q), (op, q+high)))
        else:
            labels.append((op, q+low, 2*len(table)) if op == "decX" else (op, q, q))
            labels.append((op, q+high, q+empty))
    return tuple(labels)+(("halt",),)


def check_source(table, x, y, bit, values, flip=None):
    """Run the source independently. Keep the hypothetical schedule alive after HALT."""
    program = schedule(table)
    machine = source(table)
    stop = len(machine)-1
    c = State(bit, x, y)
    states = []
    for t, wire in enumerate(values):
        q = t % len(table)
        if t == flip:
            c = State(2*q+1-(c.pc % 2), x, y)
        if c.pc == stop:
            if wire:
                raise AssertionError(("stopped", t, c, wire))
        elif c != State(2*q+wire, x, y):
            raise AssertionError(("live", t, c, wire, x, y))
        states.append(c)
        c = c.step(machine)
        op = program[q][0]
        if op == "decX":
            x = max(x-1, 0)
        elif op == "incY":
            y += 1
        else:
            y = max(y-1, 0)
    if (states[-1].pc == stop) != (values[-1] == 0):
        raise AssertionError(("endpoint", states[-1], values[-1]))
    return tuple(states)


def replay(word, backend="auto", flip=None):
    table, x, y, bit = unpack(word)
    ps = compile_line(table, x, y)
    if flip is not None and not 0 <= flip <= len(ps)-len(table)-1:
        raise ValueError("a full stable cycle must remain")
    trial = trace(ps, bit, backend, flip)
    return trial, check_source(table, x, y, bit, trial.values, flip)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--bit", default=1, type=int, choices=(0, 1))
    parser.add_argument("--flip", type=int)
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    args = parser.parse_args()
    word = pack(PARITY, args.x, args.y, args.bit)
    answer, history = replay(word, args.backend, args.flip)
    print("input", word, "gates", len(history)-1, "first 0011", answer.first)
    for tick, config in enumerate(history):
        print(tick, config, "wire", answer.values[tick], "*" if tick == args.flip else "")
        if config.pc == 2*len(PARITY) and (args.flip is None or args.flip <= tick):
            break
