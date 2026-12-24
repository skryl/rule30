"""Relay and repeat a NOR-controlled write with three further memory cells."""

from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def load(a, b, c, d, e, f):
    return f"{f}{e}{d}{c}1000000{b}1000000{a}1000000110010110011111"


def drive(a, b, c, d, e):
    return (c & d, 0, 1-c, e)[2*a+b]


def advance(a, b, c, d, e, f):
    gate = 1-(a | b)
    return (c ^ gate, d ^ int(a == b), e ^ gate, f ^ drive(a, b, c, d, e))


def replay(a, b, c, d, e, f, cycles, west="", backend="auto"):
    row = Row(west+load(a, b, c, d, e, f), -29-len(west))
    probes = []
    for n in range(cycles):
        s = 4096*n
        probes.extend([
            (s, s-29, load(a, b, c, d, e, f)),
            (s+1, s-1, "0"),
            (s+4, s-4-18, f"{c}0{1-b}"),
            (s+5, s-5-16, str(int(b == c))),
            (s+5, s-5, str(a)),
            (s+8, s-8-10, f"{b^c}{1-b}1"),
            (s+9, s-9-8, str(int(b == c))),
            (s+9, s-9, str(int(a == b))),
            (s+12, s-12-2, f"{a^b^c}{1-b}{1-(a&b)}"),
            (s+13, s-13, str(c ^ (1-(a|b)))),
        ])
        c, d, e, f = advance(a, b, c, d, e, f)
    s = 4096*cycles
    probes.append((s, s-29, load(a, b, c, d, e, f)))
    name, records = sample(row, [(t, i, len(v)) for t, i, v in probes], backend)
    states = []
    for (t, i, v), actual in zip(probes, records, strict=True):
        if v != actual:
            raise AssertionError((t, i, v, actual))
        if t % 4096 == 0:
            states.append(actual[:4][::-1])
    return name, states


if __name__ == "__main__":
    for inputs in product((0, 1), repeat=6):
        replay(*inputs, 3, "1101001101")
    print("All 64 six-bit assignments passed three complete cycles", flush=True)
    for a, b in product((0, 1), repeat=2):
        print(a, b, replay(a, b, 0, 0, 1, 0, 8), flush=True)
