"""Observe consecutive physical two-entry tests after a population pulse."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_selector_next.compass_bell_crest_selector_next import encode as front
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def encode(w, a, b, c, d, program, launch=True):
    r = front(w, a, b, c, d, launch)
    if len(binary(program)) % 2:
        raise ValueError("expected pairs of bits")
    fields = []
    for i in range(0, len(program), 2):
        e, f = map(int, program[i:i+2])
        fields.append(str(1-f)+str((1-f) ^ e))
    return Row("".join(reversed(fields))+r.data, r.start-len(program), r.left, r.right)


def trace(r, t, n):
    # Independent integer update in the frame site-time.
    high = -19+2*(t+n)+1
    x = int("".join(str(r[i]) for i in range(r.start, high))[::-1], 2)
    trail = 0
    states, slots = [], []
    for u in range(t+n+1):
        if u >= t:
            k = 2*(t+n-u)
            states.append((x >> k) & 1)
            if k:
                slots.append(((x ^ trail) >> k) & 1)
        trail ^= ~x
        x ^= (x >> 1) | (x >> 2)
    return "".join(map(str, states)), "".join(map(str, slots))


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    tick: int
    states: str
    slots: str


def replay(w, a, b, c, d, program, backend="auto"):
    r = encode(w, a, b, c, d, program)
    t = 112+435*len(w)+17*w.count("1")
    n = len(program)//2
    probes = [(t+i, t-19-i, 1) for i in range(n+1)]
    machine, readings = sample(r, probes, backend)
    states, slots = trace(r, t, n)
    if states != "".join(readings) or int(states[0]) != (c, d)[(a, b)[w.count("1") % 2]]:
        raise AssertionError("incorrect signal")
    for i in range(n):
        def changed(*fields):
            data = list(program)
            for field in fields:
                j = 2*i+field
                data[j] = str(1-int(data[j]))
            return encode(w, a, b, c, d, "".join(data))

        def sensitive(row):
            return sample(row, [probes[i+1]], backend)[1][0] != states[i+1]

        if [sensitive(changed(f)) for f in (0, 1)] != [slots[i] == "0", slots[i] == "1"]:
            raise AssertionError(("wrong operand", i))
        other = changed(0, 1)
        diffs = [j+r.start for j, (x, y) in enumerate(zip(r.data, other.data)) if x != y]
        if diffs != [-21-2*i]:
            raise AssertionError(("wrong initial difference", i))
        alt, alt_slots = trace(other, t, n)
        if states[:i+1] != alt[:i+1] or states[i+1] == alt[i+1]:
            raise AssertionError(("wrong result change", i))
        if i+1 < n and (slots[i+1] != alt_slots[i+1]) != ((t+i+1) % 2 == 0):
            raise AssertionError(("wrong next operand", i))
    return Result(machine, len(r.data), t, states, slots)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("w")
    for arg in "abcd":
        parser.add_argument(arg, type=int, choices=(0, 1))
    parser.add_argument("program")
    parser.add_argument("--backend", default="auto")
    print(replay(**vars(parser.parse_args())))
