"""Run the fixed 3384-phase cyclic tag source on its literal binary tape."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.compass_bell.seven.compass_bell_aperture_seven import HEADER, encode
from research.general.orbits.orbits import sample


def alphabet():
    yield from (("sc",), ("sd", 0), ("sd", 1), ("si",), ("flag",))
    for x in range(4):
        for op in ("kc", "kd", "ki"):
            yield op, x
    for t in range(7):
        yield "ec", t
        yield "ed", t
        for p in range(8):
            yield "ei", t, p
        for x, y in product(range(4), repeat=2):
            for op in ("dc", "dd", "di"):
                yield op, t, x, y


ALPHABET = tuple(alphabet())
INDEX = {a: i for i, a in enumerate(ALPHABET)}
BASE = len(ALPHABET)
SIZE = 8*BASE
MARK = INDEX["flag",]


def delta(a):
    match a:
        case ("kc", z) | ("dd", _, _, z):
            return 2*z
        case ("sd", b):
            return 5*b
        case ("ei", _, p):
            return -p % 8
        case ("flag",):
            return 1
        case _:
            return 0


@lru_cache(maxsize=None)
def token(a):
    j = INDEX[a]
    return bytes(j) + b"\1" + bytes(BASE*(8+delta(a))-1-j)


def binary(tokens):
    return b"".join(map(token, tokens))


def finish(t, x, y, z):
    a, b, c = (x-2*z+y) % 4, (x-z) % 4, x
    if t == 0 and b & c & 2 and not a & 1 and (b | c) & 1:
        for _ in range(8):
            yield ("flag",)
    first = (b & 2) and not ((a | c) & 2)
    left = int(t != 0) if first else a & 1
    v = (left ^ ((b | c) & 1)) | (b & 2)
    yield "di", (t+1) % 7, v, v


def output(p, a):
    match a:
        case ("kc", x):
            yield "kd", (p//2+x) % 4
        case ("sc",):
            yield "sd", int(p == 4)
        case ("dc", t, x, y):
            yield "dd", t, x, y
        case ("ec", t):
            yield "ed", t
        case ("kd", x):
            if p == 4:
                yield "ki", 2
                yield "ki", 0
            else:
                yield "ki", x
        case ("sd", _):
            yield ("si",)
        case ("dd", t, x, y):
            z = (p//2+y) % 4
            if p & 1:
                yield from finish(t, x, y, z)
            else:
                yield "di", t, x, z
        case ("ed", t):
            if p & 1:
                t = (t+1) % 7
                yield "di", t, 0, 0
                yield "di", t, 0, 0
            yield "ei", t, p
        case ("ki", x):
            yield "kc", x
        case ("si",):
            yield ("sc",)
        case ("di", t, x, y):
            yield "dc", t, x, y
        case ("ei", t, _):
            yield "ec", t
        case ("flag",):
            return
        case _:
            raise ValueError(a)


@lru_cache(maxsize=None)
def rule(i):
    if not 0 <= i < SIZE:
        raise ValueError("bad phase")
    p, j = divmod(i, BASE)
    return binary(output(p, ALPHABET[j]))


def initial(bits):
    if any(b not in (0, 1) for b in bits):
        raise ValueError("payload must contain bits")
    x = HEADER + sum(int(b) << (i+11) for i, b in enumerate(bits))
    m = len(bits)+16
    n = 2 << m.bit_length()
    data = tuple(((x >> i) & 1) | (2 if i in (0, 12, 13) else 0) for i in range(m))
    return n, data


def symbols(n, t, data):
    return ([("kc", 2), ("kc", 0)]*(n//2) + [("sc",)] +
            [("dc", t, x, x) for x in data] + [("ec", t)])


def frame(n, t, data):
    return binary(symbols(n, t, data))


def scan(tape, phase):
    """Pop the entire old tape. Skip runs of zeroes by exact phase addition."""
    j = tape.find(b"\1")
    new = []
    while j >= 0:
        slot = (phase+j) % SIZE
        if slot == MARK:
            return None, slot, j
        new.append(rule(slot))
        j = tape.find(b"\1", j+1)
    return b"".join(new), (phase+len(tape)) % SIZE, len(tape)


@dataclass(frozen=True)
class Result:
    data_ticks: int
    scans: int
    bit_steps: int
    marked: bool
    initial_length: int
    remaining: int | None


def step_line(t, data):
    """Direct local calculation for checking one complete set of tag scans."""
    new = []
    hit = False
    for i in range(len(data)):
        a, b, c = data[i-2] if i >= 2 else 0, data[i-1] if i else 0, data[i]
        if t == 0 and b & c & 2 and not a & 1 and (b | c) & 1:
            hit = True
        first = (b & 2) and not ((a | c) & 2)
        left = int(t != 0) if first else a & 1
        new.append((left ^ ((b | c) & 1)) | (b & 2))
    return hit, tuple(new)+(0, 0)


class Compressed:
    """Represent each one by its two zero-run lengths. No clock shortcuts."""

    def __init__(self):
        import numpy as np
        self.np = np
        self.width = np.array([len(token(a)) for a in ALPHABET], dtype=np.int64)
        self.images = []
        for j in range(SIZE):
            p, i = divmod(j, BASE)
            image = tuple(INDEX[a] for a in output(p, ALPHABET[i]))
            self.images.append(image)
        self.single = np.array([x[0] if len(x) == 1 else -1 for x in self.images],
                               dtype=np.int32)

    def frame(self, n, t, data):
        return self.np.array([INDEX[a] for a in symbols(n, t, data)], dtype=self.np.int32)

    def size(self, tape):
        return int(self.width[tape].sum())

    def scan(self, tape, phase):
        np = self.np
        pos = np.empty(len(tape)+1, dtype=np.int64)
        pos[0] = 0
        np.cumsum(self.width[tape], out=pos[1:])
        # Each token's marker is at its alphabet index.
        ones = pos[:-1]+tape
        slots = (ones+phase) % SIZE
        hit = slots == MARK
        if hit.any():
            return None, MARK, int(ones[hit.argmax()])
        new = self.single[slots]
        if new.min() < 0:
            new = np.fromiter((i for u in slots for i in self.images[u]), dtype=np.int32)
        length = int(pos[-1])
        return new, (phase+length) % SIZE, length


def replay(payload, ticks=1, backend="auto", *, compressed=False):
    if payload < 0 or ticks < 1:
        raise ValueError("expected nonnegative data and positive tick count")
    bits = [(payload >> i) & 1 for i in range(payload.bit_length())]
    n, data = initial(bits)
    size = len(data)
    engine = Compressed() if compressed else None
    draw = engine.frame if engine else frame
    size_of = engine.size if engine else len
    advance = engine.scan if engine else scan
    tape = draw(n, 0, data)
    original = size_of(tape)
    phase = scans = steps = 0
    for j in range(ticks):
        t = j % 7
        _, (line,) = sample(encode(payload), [(j, 1, size+j)], backend)
        if line != "".join(str(v & 1) for v in data[j:]):
            raise AssertionError(("incorrect data at entrance", j))
        hit, data = step_line(t, data)
        for r in range(3*(n-1)):
            tape, phase, offset = advance(tape, phase)
            scans += 1
            steps += offset
            if tape is None:
                if not hit or r+1 != 3*(n-1):
                    raise AssertionError(("unexpected marked one", j, r))
                return Result(j+1, scans, steps, True, original, None)
        n *= 2
        expected = draw(n, (j+1) % 7, data)
        same = engine.np.array_equal(tape, expected) if engine else tape == expected
        if hit or phase != 0 or not same:
            raise AssertionError(("bad tag transition", j))
    _, (line,) = sample(encode(payload), [(ticks, 1, size+ticks)], backend)
    if line != "".join(str(v & 1) for v in data[ticks:]):
        raise AssertionError("incorrect data at return")
    return Result(ticks, scans, steps, False, original, size_of(tape))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("payload", type=lambda v: int(v, 0), nargs="?", default=2)
    parser.add_argument("--ticks", type=int, default=1,
                        help="data updates to run, with doubling clock length")
    parser.add_argument("--compressed", action="store_true",
                        help="use NumPy to store runs of zeros between successive ones")
    opts = parser.parse_args()
    print(replay(opts.payload, opts.ticks, compressed=opts.compressed))
