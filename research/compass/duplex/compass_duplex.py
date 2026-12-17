"""Directional signed register, local writes and stationary zero signal."""
import argparse
from dataclasses import dataclass
from functools import lru_cache
from subprocess import run

from research.general.branches.branch import INVERSE_EXE, restore
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


TICKS = 310
MARKER = "11010101000"


def columns(width, c, d, count):
    """Columns of the periodic rail, ordered to the left."""
    values = []
    for _ in range(count):
        values.append(c)
        c, d = ((c >> 1) | ((c & 1) << (width-1))) ^ (c | d), c
    return tuple(values)


PREFIX = columns(18, 0x1ff7f, 0, 40+1962)
DECADE = columns(10, 511, 341, 155)


def rail(t, ray):
    return DECADE[(31-ray-t) % 155] >> ((t+6) % 10) & 1


LEFT = "".join(str(c & 1) for c in PREFIX[40:])
RIGHT = "".join(str(rail(0, j)) for j in range(9, 164))
BORDER = tuple(rail(t, 9) + 2*rail(t, 10) for t in range(TICKS))


def seed(b, e=0):
    if b not in (0, 1) or e not in (0, 1):
        raise ValueError("expected binary direction and mode")
    start = "".join(str(c & 1) for c in reversed(PREFIX[:40]))
    return Row(start + f"000{int(e)}00{int(b)}1", -39, LEFT, RIGHT)


def inverse(ticks, word, backend):
    """Invert one finite window. Each right boundary bit comes from the rail."""
    if backend == "python" or (backend == "auto" and not INVERSE_EXE.is_file()):
        return restore(ticks, word, BORDER)
    data = f"{ticks}\n{''.join(map(str, BORDER))}\n{word}\n"
    output = run([INVERSE_EXE, backend], input=data, capture_output=True,
                 text=True, check=True)
    name, cells = output.stdout.splitlines()
    if len(cells) != len(word) or backend not in ("auto", name):
        raise AssertionError("unexpected inverse scan")
    return cells


def install(b, e, y, backend="auto"):
    """A finite initial patch for an arbitrary signed counter value."""
    row = seed(b, e)
    z = y if b else -y
    pos = TICKS*z
    if z < 0:
        start = -39+67488*z
        data = inverse(-pos, cone(row, start, 9), backend)
    else:
        start = -39-1182*z
        _, (data,) = sample(row, [(pos, start+pos, 9-start)], backend)
    return Row(data, start+pos, LEFT, RIGHT)


@dataclass(frozen=True)
class Port:
    a: int
    b: int
    c: int
    d: int
    e: int
    f: int

    @staticmethod
    def from_raw(bits):
        return Port(*map(int, bits[::-1]))

    def raw(self):
        return f"{self.f}{self.e}{self.d}{self.c}{self.b}{self.a}"

    def scratch(self):
        a, b, c, d, e, f = self.a, self.b, self.c, self.d, self.e, self.f
        return Port(a, b, c, d ^ (a & (b == c)), e ^ ((d == c) & (a | b)),
                    f ^ ((e == d) & (b | c)))

    def commit(self):
        a, b, c, d, e, f = self.a, self.b, self.c, self.d, self.e, self.f
        op = ((1-d) if b else c & d) if a else b & (c == d)
        return Port(1-a, b ^ (1-a), c, d, e ^ (a & (b == c)), f ^ op)

    def advance(self):
        if self.a != 1:
            raise ValueError("the recurring operation needs the active port")
        b, c, d, e = self.b, self.c, self.d, self.e
        if b:
            high = (c | d) if e else (1-c) & d
        else:
            high = c & (1-d) if e else (1-c) | d
        return Port(1, b, 1-c, d ^ (b == c), e, self.f ^ high)

    def value(self):
        b, c, d, e = self.b, self.c, self.d, self.e
        polarity = ((c ^ e) & d) if b else ((c | d) if e else (1-c) & d)
        return c + 2*d + 4*(self.f ^ polarity)


@dataclass(frozen=True)
class Reader:
    indices: tuple
    raw: tuple
    serial: tuple

    def read(self, bits, *, serial=False):
        if len(bits) > len(self.indices) or not set(bits) <= {"0", "1"}:
            raise ValueError("expected a binary word within the reader width")
        table = self.serial if serial else self.raw
        value = 0
        for i, v in enumerate(bits):
            if table[value][i] != v:
                value += 1 << i
        return value


def evolve(word, depth, ticks):
    """Independent bounded calculation in the moving frame."""
    mask = (1 << depth)-1
    for t in range(ticks):
        word |= BORDER[t % TICKS] << depth
        word = (word ^ ((word >> 1) | (word >> 2))) & mask
    return word


def collect(word, depth, indices):
    """Sample one physical column at the indexed times."""
    mask = (1 << depth)-1
    bits = []
    for t in range(indices[-1]+1):
        if t == indices[len(bits)]:
            bits.append(str((word >> (depth-1-t)) & 1))
        word |= BORDER[t % TICKS] << depth
        word = (word ^ ((word >> 1) | (word >> 2))) & mask
    return "".join(bits)


@lru_cache(maxsize=16)
def calibrate(b, e, width=6):
    if width < 1:
        raise ValueError("expected a positive width")
    depth = max(12, 3*width)
    while True:
        phases = [int(cone(seed(b, e), 9-depth, 9)[::-1], 2)]
        for _ in range(1, 1 << width):
            phases.append(evolve(phases[-1], depth, TICKS))
        indices = tuple(depth-(phases[0] ^ phases[1 << i]).bit_length()
                        for i in range(width))
        if max(indices) < depth:
            break
        depth *= 2
    if len(set(indices)) != width or sorted(indices) != list(indices):
        raise AssertionError("addresses out of order")
    raw, serial = [], []
    for y in range(1 << width):
        word = phases[y if b else -y]
        raw.append("".join(str((word >> (depth-1-i)) & 1) for i in indices))
        serial.append(collect(word, depth, indices))
    if len(set(raw)) < len(raw) or len(set(serial)) < len(serial):
        raise AssertionError("unable to recover some inputs")
    return Reader(indices, tuple(raw), tuple(serial))


def replay(b, e, y, rounds=8, width=6, backend="auto"):
    """Replay a complete installed row, without interventions."""
    if rounds < 0:
        raise ValueError("expected a nonnegative number of rounds")
    reader = calibrate(b, e, width)
    row = install(b, e, y, backend)
    offset = TICKS*(y if b else -y)
    windows = [(t, -7, 11, ("marker", t)) for t in range(rounds*TICKS+1)]
    for n in range(rounds+1):
        tick = TICKS*n
        for d in ((0, 2, 4) if n < rounds else (0,)):
            windows.append((tick+d, offset+tick+d+3, 6, ("port", n, d)))
        for i, delay in enumerate(reader.indices):
            windows.append((tick, offset+tick+8-delay, 1, ("raw", n, i)))
            windows.append((tick+delay, offset+tick+8, 1, ("sample", n, i)))
    windows.sort()
    _, output = sample(row, [w[:3] for w in windows], backend)
    cells = {w[3]: bits for w, bits in zip(windows, output)}
    hits = [t for t in range(rounds*TICKS+1) if cells["marker", t] == MARKER]
    if hits != ([-offset] if 0 <= -offset <= rounds*TICKS else []):
        raise AssertionError(("marker", hits))
    records = []
    for n in range(rounds+1):
        current = y + (n if b else -n)
        port = Port.from_raw(cells["port", n, 0])
        if (port.a, port.b, port.e, port.value()) != (1, b, e, current % 8):
            raise AssertionError(("port", n, port, current))
        if n < rounds:
            for expected, key in ((port.scratch(), (n, 2)), (port.commit(), (n, 4)),
                                  (port.advance(), (n+1, 0))):
                if expected.raw() != cells["port", key[0], key[1]]:
                    raise AssertionError((key, port, expected, cells["port", key[0], key[1]]))
        direct = "".join(cells["raw", n, i] for i in range(width))
        serial = "".join(cells["sample", n, i] for i in range(width))
        if (reader.read(direct) != current % (1 << width) or
                reader.read(serial, serial=True) != current % (1 << width)):
            raise AssertionError(("samples", n, direct, serial, current))
        records.append((TICKS*n, current, port, direct, serial))
    return hits, records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("value", nargs="?", type=int, default=3)
    parser.add_argument("--direction", type=int, default=0, choices=[0, 1])
    parser.add_argument("--mode", type=int, default=0, choices=[0, 1])
    parser.add_argument("--width", type=int, default=6)
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "avx512", "avx2", "scalar", "python"])
    args = parser.parse_args()
    hits, records = replay(args.direction, args.mode, args.value, args.rounds,
                           args.width, args.backend)
    print("Tap delays", calibrate(args.direction, args.mode, args.width).indices)
    print("   tick    Y  ABCDEF   raw     serial")
    for t, y, port, direct, serial in records:
        print(f"{t:7d} {y:4d}  {port.raw()[::-1]}   {direct}  {serial}")
    print("All zero reports through tick", TICKS*args.rounds, hits)
