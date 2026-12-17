"""Single-cell moving appointments with a five-state terminal date test.

The reader receives a fixed cyclic program, elapsed date and one Rule 30 bit.
The update and scan are external computations. The sampler reduces requests
by exact frame periods and has no access to the program or the initial word.
"""

import argparse
from dataclasses import dataclass

from research.penta.veil.penta_veil import Cell, MATCH, Q, Rays, compile_row, dimensions, rep
from research.general.rule30.rule30 import Program


def alarm(t):
    """Read the strobe date in octal starting at the least significant digit."""
    digits = oct(t)[2:][::-1]
    first = digits.find("1")
    return digits[0] != "0" and first >= 0 and digits[first+1:first+2] == "1"


def radix(program):
    return 1 + sum(map(len, program.rules))


def pack(program, face, remaining):
    k, e, m = dimensions(face)
    if remaining:
        residue = 4*8**e - 4*rep(m) - 1
    else:
        residue = face + 8**k
    code = 2*(remaining + radix(program)*face)
    return residue + 8**(e+1)*(1+8*code)


def unpack(program, t):
    cut = oct(t)[2:][::-1].index("1")
    return divmod((t >> (3*(cut+1))) // 2, radix(program))


def address(program, t):
    if t % 8 == 0:
        return 3 * (len(oct(t+2))-3)
    face, remaining = unpack(program, t)
    k, e, _ = dimensions(face)
    return 3*(e if remaining else k)+1


def step(program, t, bit):
    if t % 8 == 0:
        return pack(program, t+2, 0) if bit else 8*t+16
    if alarm(t):
        return t
    face, remaining = unpack(program, t)
    k, e, _ = dimensions(face)
    if remaining:
        app = program.rules[(k-1) % len(program.rules)]
        d = int(app[-remaining])
        return pack(program, face + (6 if d == bit else 4)*8**e, remaining-1)
    count = len(program.rules[k % len(program.rules)]) if bit else 0
    charge = 3 if face // 8**k % 8 == 4 else 1
    return pack(program, face + charge*8**k, count)


@dataclass(frozen=True)
class Event:
    time: int
    rank: int
    observed: Cell
    later: int


class Periodic:
    def __init__(self, row):
        self.sample = Rays(row)

    def __call__(self, t, rank):
        p = 2**(rank+1)
        short = self.sample(t % p, rank)
        return Cell(Q.P*t, Q.P*t+short.ray, short.bit)


def observe(program, sample):
    t = 0
    while not alarm(t):
        index = address(program, t)
        point = sample(t, index)
        later = step(program, t, point.bit)
        if later <= t:
            raise AssertionError("nonincreasing clock")
        yield Event(t, index, point, later)
        t = later


def replay(word, program=MATCH, visits=8):
    """Compare the externally scheduled bits to a separate tag interpreter."""
    events = []
    sampler = Periodic(compile_row(word))
    stream = observe(program, sampler)
    bindings = {}
    for i in range(len(word)):
        if len(events) == visits:
            return events
        event = next(stream)
        if event.rank != 3*i or event.observed.bit != (i+1 == len(word)):
            raise AssertionError(("boot", i, event))
        events.append(event)
    for k, (phase, queue) in enumerate(program.states(word, visits)):
        if len(events) != 2*k+len(queue):
            raise AssertionError("bad event count")
        expected = not queue
        if alarm(events[-1].later) != expected:
            raise AssertionError(("exhaustion", queue, events[-1]))
        if expected or len(events) == visits:
            return events
        head = next(stream)
        events.append(head)
        if head.rank != 3*k+1 or head.observed.bit != int(queue[0]):
            raise AssertionError(("head", queue, head))
        if k >= len(word) and head.observed.ray != bindings[k]:
            raise AssertionError(("return", head))
        app = program.rules[phase] if queue[0] == "1" else ""
        for j in range(len(app)):
            if len(events) == visits:
                return events
            event = next(stream)
            events.append(event)
            index = k + len(queue) + j
            if event.rank != 3*index+1:
                raise AssertionError(("mask", j, event))
            bindings[index] = event.observed.ray
    raise AssertionError("escaped the event bound")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rules", default="00,01")
    ap.add_argument("--words", default="10,01")
    ap.add_argument("--events", type=int, default=8)
    args = ap.parse_args()
    if args.events < 1:
        ap.error("use at least one event")
    for w in args.words.split(","):
        trace = replay(w, Program(tuple(args.rules.split(","))), args.events)
        print(w, "events", len(trace))
        for i, event in enumerate(trace):
            cell = event.observed
            print(f" {i} {event.time:o} tick={cell.tick} site={cell.site} bit={cell.bit}")
        t = trace[-1].later
        print(f" next={t:o} alarm={alarm(t)}")


if __name__ == "__main__":
    main()
