"""Two-counter programs with two distinct instruction words per round.

Each final test writes the next word's selector in the Rule 30 row.
The words may disagree at intermediate steps. Their register offsets
must agree at the end of one round.
"""

import argparse

from research.compass_growth.counter_line.compass_growth_counter_line import OPS, combine, driver, profile, trace
from research.general.rule30.rule30 import binary
from research.two_ray.overview.two_ray import State


def span(length):
    if length < 1:
        raise ValueError("empty arm")
    x = (("decX", 0, 1),)*length
    y = (("decY", 0, 1),)*length
    return x+y, y+x


RACE = span(1)


def offsets(arm):
    debit = [0, 0]
    credit = [0, 0]
    for op, normal, zero in arm:
        if op not in OPS or normal not in (0, 1) or zero not in (0, 1):
            raise ValueError("invalid instruction")
        j = int(op.endswith("Y"))
        if op.startswith("inc"):
            credit[j] += 1
        elif credit[j]:
            credit[j] -= 1
        else:
            debit[j] += 1
    return tuple(debit), tuple(credit)


def validate(arms):
    if len(arms) != 2 or not arms[0] or len(arms[0]) != len(arms[1]):
        raise ValueError("expected two words of the same positive length")
    if arms[0][0][0] != "decX" or any(cell[0] == "incX" for cell in arms[0]):
        raise ValueError("the low arm must begin with DECX and cannot increment X")
    if offsets(arms[0]) != offsets(arms[1]):
        raise ValueError("unbalanced register maps")


def pack(arms, x, y, bit):
    validate(arms)
    if bit not in (0, 1):
        raise ValueError("nonbinary initial label")

    def word(arm):
        return "".join(f"{OPS.index(op):02b}"[::-1]+str(int(normal))+str(int(zero))
                       for op, normal, zero in arm)

    words = "".join("1"+v for v in word(arms[0]))+"0"+word(arms[1])
    return str(int(bit))+combine(len(arms[0]), words, x, y)


def unpack(word):
    def split(bits):
        i = 0
        while i+1 < len(bits) and bits[i] == "1":
            i += 2
        if i == 0 or i >= len(bits) or bits[i] != "0":
            raise ValueError("empty or unterminated field")
        return bits[1:i:2], bits[i+1:]

    def cells(bits):
        if len(bits) != 4*length:
            raise ValueError("wrong arm length")
        return tuple((OPS[int(bits[i:i+2][::-1], 2)], int(bits[i+2]), int(bits[i+3]))
                     for i in range(0, len(bits), 4))

    if not binary(word):
        raise ValueError("missing input")
    k, rest = split(word[1:])
    length = int(k[::-1], 2)+1
    words, rest = split(rest)
    low, high = split(words)
    x, y = split(rest)
    if not y:
        raise ValueError("missing Y")
    arms = cells(low), cells(high)
    validate(arms)
    return arms, int(x[::-1], 2), int(y[::-1], 2), int(word[0])


def source(arms):
    """Ordinary labels 2*q+b encode word b at phase q. Label 2*M is HALT."""
    validate(arms)
    labels = []
    period = len(arms[0])
    for q in range(period):
        for bit in (0, 1):
            op, normal, zero = arms[bit][q]
            if q+1 < period:
                normal = zero = 2*(q+1)+bit
            if op == "decX" and bit == 0:
                zero = 2*period
            labels.append((op, normal, zero) if op.startswith("dec") else (op, normal))
    return tuple(labels)+(("halt",),)


def compile_line(arms, x, y):
    """Three potential tests at most. No access to the live arm or its history."""
    validate(arms)
    if min(x, y) < 0:
        raise ValueError("negative counter")
    period = len(arms[0])
    length = (x+y+period+1)*period+1
    debit = 0
    result = []
    for t, flags in enumerate(zip(*(profile(a, length) for a in arms))):
        q = t % period
        debit += int(arms[0][q][0] == "decX")
        images = [0, 1]
        if q+1 == period:
            for b, (axis, threshold) in enumerate(flags):
                _, normal, zero = arms[b][q]
                images[b] = zero if threshold is not None and (x, y)[axis] <= threshold else normal
        if x < debit:
            images[0] = 0
        result.append(driver(*images))
    return tuple(result)


def check_source(arms, x, y, bit, values, flip=None):
    """Compare the active source PC and both register amounts at every tick."""
    machine = source(arms)
    period = len(arms[0])
    c = State(bit, x, y)
    amounts = [[x, y], [x, y]]
    states = []
    for t, wire in enumerate(values):
        q = t % period
        if q == 0 and amounts[0] != amounts[1]:
            raise AssertionError(("boundary", t, amounts))
        if t == flip:
            c = State(1-c.pc % 2, *amounts[0])
        if c.pc == 2*period:
            if wire:
                raise AssertionError(("halted", t, c, wire))
        elif c != State(2*q+wire, *amounts[wire]):
            raise AssertionError(("source", t, c, wire, amounts))
        states.append(c)
        c = c.step(machine)
        for arm, current in zip(arms, amounts):
            op = arm[q][0]
            j = int(op.endswith("Y"))
            current[j] = current[j]+1 if op.startswith("inc") else max(current[j]-1, 0)
    if (states[-1].pc == 2*period) != (values[-1] == 0):
        raise AssertionError(("endpoint", states[-1], values[-1]))
    return tuple(states)


def replay(word, backend="auto", flip=None):
    arms, x, y, bit = unpack(word)
    ps = compile_line(arms, x, y)
    period = len(arms[0])
    if flip is not None and (not 0 <= flip <= len(ps)-period-1 or flip % period):
        raise ValueError("edits must be at a round boundary through the start of the stable round")
    trial = trace(ps, bit, backend, flip)
    return trial, check_source(arms, x, y, bit, trial.values, flip)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--span", type=int, default=1)
    parser.add_argument("--bit", default=0, type=int, choices=(0, 1))
    parser.add_argument("--flip", type=int)
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    args = parser.parse_args()
    program = span(args.span)
    word = pack(program, args.x, args.y, args.bit)
    answer, history = replay(word, args.backend, args.flip)
    machine = source(program)
    print("input", word, "gates", len(history)-1, "first 0011", answer.first)
    for tick, c in enumerate(history):
        print(tick, c, machine[c.pc][0], "wire", answer.values[tick], "*" if tick == args.flip else "")
        if c.pc == len(machine)-1 and (args.flip is None or args.flip <= tick):
            break
