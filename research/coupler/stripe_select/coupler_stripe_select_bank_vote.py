"""Trace two returned outputs of a conditional write on a finite Rule 30 seed."""

from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PERIOD = 2048


def word(p, q, r, z=1):
    return 0xDE0D3D30 + z + (p << 1) + (q << 3) + (r << 21)


def seed(p, q, r):
    return Row(f"{word(p, q, r):032b}"[::-1])


def check(frames, p, q, r, z):
    """The windows on physical sites T+v through T+v+31 are from one orbit."""
    def ray(v, j):
        if not 0 <= j-2*v < 32:
            raise IndexError((v, j))
        return int(frames[v][j-2*v])

    def fire(j, v, b):
        if (ray(v, j) != b or
                (ray(v+1, j+3), ray(v+1, j+4)) != (0, 1) or
                (ray(v+2, j+3), ray(v+2, j+4), ray(v+2, j+5)) != (b, b, 1) or
                ray(v+3, j+5) != 1-b):
            raise AssertionError(("emission", j, v, b))

    def raw(v):
        return ray(v, 30) | (ray(v, 29) & ray(v, 31))

    def point(v):
        b = raw(v)
        enable = ray(v, 29) ^ b
        return b ^ (v % 2), enable, enable & (ray(v, 27) ^ b)

    if int(frames[0][::-1], 2) != word(p, q, r, z):
        raise AssertionError(("entrance", p, q, r, z))
    fire(3, 0, q)
    fire(27, 11, 1-r)
    pulses = tuple((ray(v, 25), ray(v, 26)) for v in (11, 12))
    if pulses != ((1-q, 0), (p, 0)):
        raise AssertionError(("incoming", pulses))
    reads = tuple(point(v) for v in (11, 12, 13))
    if reads != ((r, 1, 0), (r, 0, 0), (r, q, q & p)):
        raise AssertionError(("control", reads))
    if raw(14) != r ^ (q & p) or ((ray(14, 30), ray(14, 31)) == (0, 1)) != bool(q):
        raise AssertionError("gate output")
    a, b = ray(15, 31), ray(15, 33)
    if q:
        fire(27, 13, a)
        if a != 1-raw(14):
            raise AssertionError("active polarity")
    packet = (0x52C7FA40 if r else 0x52D68F18) + a + 2*(b ^ r) + 4*b
    if int(frames[15][:0:-1], 2) != packet:
        raise AssertionError("feedback packet")
    if 2*a+b != (2*p+q+2+r) % 4:
        raise AssertionError("increment")
    return a, b, z ^ (1-(q | r))


def replay(p, q, r, cycles=4, backend="auto"):
    if cycles <= 0:
        raise ValueError("supply a positive cycle count")
    windows = [(k*PERIOD+v, k*PERIOD+v, 32) for k in range(cycles) for v in range(17)]
    windows.append((cycles*PERIOD, cycles*PERIOD, 32))
    engine, frames = sample(seed(p, q, r), windows, backend)
    numbers = [2*p+q]
    z = 1
    for k in range(cycles):
        p, q, z = check(frames[17*k:17*k+17], p, q, r, z)
        if word(p, q, r, z) != int(frames[17*k+17][::-1], 2):
            raise AssertionError(("returned block", k))
        numbers.append(2*p+q)
    return engine, tuple(numbers)


def diagnostic(p, q, r, backend="auto"):
    """Run two separate modified trajectories, changing one output apiece."""
    row = seed(p, q, r)
    for i in (1, 3):
        windows = [(15, 15+i, 1), (PERIOD, PERIOD+i, 1)]
        _, (early, late) = sample(row, windows, backend, flip=(15, 15+i))
        if late == early:
            raise AssertionError(("missing effect", p, q, r, i))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--cycles", default=4, type=int)
    parser.add_argument("--diagnostics", action="store_true")
    args = parser.parse_args()
    for pins in product(range(2), repeat=3):
        engine, numbers = replay(*pins, args.cycles, args.backend)
        print(engine, pins, *numbers)
        if args.diagnostics:
            diagnostic(*pins, args.backend)


if __name__ == "__main__":
    main()
