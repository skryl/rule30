"""Two independently loaded bits at one returning stationary gate."""
from argparse import ArgumentParser
from itertools import product

from research.quick_stop.free_fresh.quick_stop_free_fresh import pull
from research.quick_stop.free_look.quick_stop_free_look import mask
from .station import choose, install, read, sensors


def encode(a, c, suffix=0):
    """Bit zero is site 1. The eastern suffix starts at site 399."""
    if a not in (0, 1) or c not in (0, 1) or suffix < 0:
        raise ValueError("expected two bits and a nonnegative suffix")
    return install(0xDAF6A5A8E | (a << 38) | (c << 28) | (suffix << 398))


def opened(z):
    return z & 7 == 7 and bool(z & 24)


def excluded():
    """Overapproximate all two-trial gaps and prepend missed trials."""
    closed = mask(lambda z: not opened(z))
    missed = mask(lambda z: not choose(z % 128))

    def earlier(bits):
        for phase in reversed(range(11)):
            bits = pull(bits, 13, (0x66F >> phase) & 1)
        return bits & missed

    at = closed & earlier(closed)
    once = earlier(at)
    twice = earlier(once)
    assert not twice
    return at.bit_count(), once.bit_count(), twice.bit_count()


def windows(row, cycles, backend="auto", comparisons=()):
    """Return all open trials through the first issue or the horizon."""
    if cycles < 4:
        raise ValueError("need at least four trials")
    _, rows = read(row, 11*cycles+76, backend)
    gates = []
    for k in range(cycles):
        t = 11*k
        word = int(rows[t][21:28][::-1], 2)
        if opened(word):
            gates.append(k)
            assert rows[t][21:24] == "111" and rows[t+1][23] == "0"
            assert rows[t+2][21:24] == "100" and rows[t+3][22] == "1"
        if k >= 3:
            assert k in gates or k-1 in gates
        if choose(word):
            if k >= 3:
                assert k-1 in gates and rows[t+2][23] == "1"
                assert sensors(rows) == t+32
            break
    for k in comparisons:
        if k not in gates:
            raise ValueError("comparison needs an open trial")
        t = k*11
        _, stop = read(row, t+86, backend, ((t+2, 23),))
        assert sensors(stop) == t+32
        assert stop[t+3][22] == "0" and stop[t+13][21] == "0"
    return tuple(gates)


def board(a, c, backend="auto", suffix=0):
    """Normal input rows, with no flips at runtime."""
    row = encode(a, c, suffix)
    engine, rows = read(row, 720, backend)
    assert row[39] == a and row[29] == c
    assert rows[266][21:24] == f"{a}{1-a}{c}"
    assert rows[267][22] == str(1-a*c)
    assert rows[296][3] == str(a*c)
    report = sensors(rows)
    assert report == (296 if a and c else None)
    return engine, rows[266][21:24], report


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("two closed trials, after one and two prior misses", *excluded())
    for a, c in product((0, 1), repeat=2):
        engine, triple, report = board(a, c, args.backend)
        row = encode(a, c)
        gates = windows(row, 125, args.backend)
        windows(row, 125, args.backend, (gates[0], gates[-1]))
        print(engine, a, c, "ABC", triple, "break", report,
              "first and last tested windows", gates[0], gates[-1])


if __name__ == "__main__":
    main()
