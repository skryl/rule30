"""Read, branch, subtract and reuse a signed word every 64 ticks."""
import argparse
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.compass.duplex.compass_duplex import Reader
from research.compass.four_signed.compass_four_signed import BASE as CLOCK, MARKER, inverse
from research.compass.switch.compass_switch import evolve
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row

TICKS = 64
PROGRAM = 0x4b1c601
CELLS = f"{PROGRAM:027b}"[::-1]
SEED = Row(MARKER + "0"*18 + CELLS, left=CLOCK.left)


@dataclass(frozen=True)
class State:
    a: int
    b: int

    def __post_init__(self):
        if not 0 <= self.a < 4:
            raise ValueError("the first register must be in 0..3")

    def advance(self):
        return State((self.a-1) % 4, self.b-(self.a == 0))

    def rank(self):
        return -4*self.b-self.a

    def port(self):
        return f"{self.b % 2}00{self.a:02b}"


def install(s, backend="auto"):
    """One finite input, a fixed period-155 left side and a blank right side."""
    z = s.rank()
    t = TICKS*z
    if z >= 0:
        start = -93*z
        _, (data,) = sample(SEED, [(t, start, 54+t-start)], backend)
    else:
        start = 992*z
        data = inverse(-t, cone(SEED, start-t, 54), backend)
    return Row(data, start, left=SEED.left)


@lru_cache(maxsize=12)
def calibrate(width=7):
    """A chooses the table. B supplies the bits to decode."""
    if width < 1:
        raise ValueError("expected a positive width")
    depth = max(8, 3*width)
    while True:
        phases = [int(cone(SEED, 23-depth, 54)[::-1], 2)]
        for _ in range(1, 4 << width):
            phases.append(evolve(phases[-1], TICKS))
        indices = tuple(depth-(phases[0] ^ phases[4 << i]).bit_length()
                        for i in range(width))
        if max(indices) < depth:
            break
        depth *= 2
    if min(indices) < 0 or sorted(set(indices)) != list(indices):
        raise AssertionError("carry addresses out of order")
    result = []
    for a in range(4):
        direct, serial = [], []
        for b in range(1 << width):
            x = phases[State(a, b).rank() % len(phases)]
            direct.append("".join(str(x >> (depth-1-i) & 1) for i in indices))
            serial.append("".join(str(evolve(x, i) >> (depth-1-i) & 1) for i in indices))
        if len(set(direct)) < len(direct) or len(set(serial)) < len(serial):
            raise AssertionError("ambiguous signed residue")
        result.append(Reader(indices, tuple(direct), tuple(serial)))
    return tuple(result)


def replay(s, rounds=12, width=7, backend="auto"):
    """All launch ports, every stationary tick and both signed readouts."""
    if rounds < 0:
        raise ValueError("expected a nonnegative number of rounds")
    readers = calibrate(width)
    origin = TICKS*s.rank()
    windows = [(t, 0, len(MARKER), ("alarm", t)) for t in range(rounds*TICKS+1)]
    for n in range(rounds+1):
        tick = n*TICKS
        windows.append((tick, origin+tick+22, 32, ("port", n)))
        windows.append((tick+23, origin+tick+23+21, 1, ("second", n)))
        if n < rounds:
            windows.append((tick+47, origin+tick+47+22, 3, ("gate", n)))
            windows.append((tick+48, origin+tick+48+22, 1, ("write", n)))
        for i, delay in enumerate(readers[0].indices):
            windows.append((tick, origin+tick+22-delay, 1, ("raw", n, i)))
            windows.append((tick+delay, origin+tick+22, 1, ("serial", n, i)))
    windows.sort()
    _, output = sample(install(s, backend), [w[:3] for w in windows], backend)
    cells = {w[3]: bits for w, bits in zip(windows, output)}
    hits = [t for t in range(rounds*TICKS+1) if cells["alarm", t] == MARKER]
    expected, records = [], []
    for n in range(rounds+1):
        if s == State(0, 0):
            expected.append(n*TICKS)
        word = cells["port", n]
        second = 1-int(cells["second", n])
        if (s.rank()*TICKS != origin+n*TICKS or word != s.port()+CELLS or
                int(word[0])+2*second != s.b % 4):
            raise AssertionError(("port", n, s, word, second))
        flag = None
        if n < rounds:
            old, clear, flag = map(int, cells["gate", n])
            w = int(cells["write", n])
            if ((old, clear, flag) != (s.b % 2, 0, int(s.a == 0)) or
                    w != old ^ flag or str(w) != cells["port", n+1][0] or
                    (n+1 < rounds and str(w) != cells["gate", n+1][0])):
                raise AssertionError(("branch", n, s, old, clear, flag, w))
        bits = []
        for mode in ("raw", "serial"):
            reading = "".join(cells[mode, n, i] for i in range(width))
            value = readers[int(word[3:5], 2)].read(reading, serial=(mode == "serial"))
            if value != s.b % (1 << width):
                raise AssertionError((mode, n, s, reading, value))
            bits.append(reading)
        records.append((TICKS*n, s, flag, *bits))
        s = s.advance()
    if hits != expected:
        raise AssertionError(("alarm", expected, hits))
    return hits, records


def supports(x):
    """Test the launch, direct gate, reset and causal flag comparison."""
    for a, p in product(range(4), range(2)):
        s = State(a, p)
        word = (x << 5) | int(s.port()[::-1], 2)
        z = evolve(word, 47)
        if z & 7 != (p | (int(a == 0) << 2)):
            return False
        if (evolve(z, 17) != ((x << 5) | int(s.advance().port()[::-1], 2)) or
                (evolve(z ^ 4, 17) & 1) == s.advance().b % 2):
            return False
    return True


def discover():
    from research.transit.study_return.transit_return import representatives
    for (p, _, _), word in representatives(TICKS):
        for _ in range(p):
            if word < (1 << 27) and supports(word):
                return word
            word = evolve(word, 1)
    raise AssertionError("no qualifying program")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", nargs="?", type=int, default=2)
    parser.add_argument("b", nargs="?", type=int, default=2)
    parser.add_argument("--rounds", type=int, default=12)
    parser.add_argument("--width", type=int, default=7)
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "scalar", "avx2", "avx512", "python"])
    parser.add_argument("--search", action="store_true")
    args = parser.parse_args()
    if args.search:
        print("Returning program", hex(discover()))
    start = State(args.a, args.b)
    hits, records = replay(start, args.rounds, args.width, args.backend)
    print("Tap delays", calibrate(args.width)[0].indices)
    print("   tick   A       B   flag   raw     serial")
    for t, u, w, raw, serial in records:
        print(f"{t:7d} {u.a:3d} {u.b:7d} {w if w is not None else '-':>6}   {raw} {serial}")
    print("Joint-zero marker ticks", hits)
