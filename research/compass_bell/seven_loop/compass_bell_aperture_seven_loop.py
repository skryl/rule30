"""Replay each moving computation and its independent diagnostics."""

from argparse import ArgumentParser
from itertools import product

from research.compass_bell.seven_duet.compass_bell_aperture_seven_duet import encode, evaluate, flight, read_time
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


DELAY = (0, 1, 11, 37, 48, 49, 50, 54, 60, 61, 70)
SITE = (30, 29, 24, 19, 15, 16, 17, 16, 18, 17, 15)


def expected(a, b):
    u = int(a == b)
    return u, u, a & (1-b), a | (1-b), u, a, u, (1-a) | b, u, b, u


def inspect(data, u, v, operator, site):
    for x, y in product(range(2), repeat=2):
        cells = list(map(int, data))
        cells[u], cells[v] = x, y
        actual = cells[site-1] ^ (cells[site] | cells[site+1])
        if actual != operator(x, y):
            raise AssertionError(("bad operation", site, x, y, actual))


def check_link(t, stage, data, a, b):
    """Data runs from relative site -32 to 63, including every required cone."""
    i, j = SITE[stage], SITE[stage+1]
    dt = DELAY[stage+1]-DELAY[stage]
    bits = expected(a, b)
    if int(data[32+i]) != bits[stage]:
        raise AssertionError(("bad input", t, stage))
    if stage == 4:
        inspect(data, 47, 49, int.__xor__, 48)
        inspect(data, 49, 50, int.__or__, 49)
        if tuple(map(int, data[49:51])) != (1-b, a & (1-b)):
            raise AssertionError(("bad refresh", t))
    if stage == 5:
        inspect(data, 48, 49, int.__xor__, 49)
    if stage == 8:
        inspect(data, 48, 50, int.__xor__, 49)
    for f in range(2):
        edited = list(data)
        edited[32+i] = str(bits[stage] ^ f)
        row = Row("".join(edited), -32)
        out = list(row.cone(j, j, dt))[-1][0]
        if out != bits[stage+1] ^ f:
            raise AssertionError(("bad link", t, stage, f))
        if stage == 4:
            echo = list(row.cone(16, 18, 13))
            want = (a ^ f, bits[0] ^ f, bits[0] ^ f, b ^ (f & (a | (1-b))))
            seen = (echo[1][0], echo[2][1], echo[12][2], echo[13][1])
            if seen != want:
                raise AssertionError(("bad echo", t, f, seen, want))


def replay(n, a, b, gate=None, backend="auto"):
    t = read_time(n)
    if gate is None:
        row = flight(n, a, b)
        end = (784, 770, 763, 882)[a+2*b]+70*n
        target = end
    else:
        row = encode(n, gate, a, b)
        end = t+80
        target = t+49 if evaluate(gate, int(a == b), a) else None
    snapshots = {read_time(k)+DELAY[j]: (15*(n-1-k), j)
                 for k in range(n) for j in range(10)}
    queries = [(i, 0, 2) for i in range(end+1)]
    queries.extend((i, c-32, 96) for i, (c, j) in snapshots.items())
    queries.sort()
    _, windows = sample(row, queries, backend)
    first = None
    for (i, _, width), data in zip(queries, windows):
        if width == 96:
            check_link(i, snapshots[i][1], data, a, b)
        elif data == "01" and first is None:
            first = i
    if first != target:
        raise AssertionError(("unexpected first alarm", n, a, b, first, target))
    return len(snapshots), first


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=4)
    parser.add_argument("--gate", type=lambda x: int(x, 0))
    args = parser.parse_args()
    for a, b in product(range(2), repeat=2):
        print(a, b, replay(args.n, a, b, args.gate))
