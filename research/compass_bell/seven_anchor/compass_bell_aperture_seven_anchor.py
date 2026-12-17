"""Fixed cyclic tag scanner for the programmable stationary 01 detector."""

from argparse import ArgumentParser
from functools import lru_cache

from research.compass_bell.seven_duet.compass_bell_aperture_seven_duet import encode, read_time
from research.compass_bell.seven_edge.compass_bell_aperture_seven_edge import PERIOD, emit as periodic, line
from research.compass_bell.seven_source.compass_bell_aperture_seven_source import (
    ALPHABET, BASE, INDEX, MARK, SIZE, Compressed, Result, binary, frame, output,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def emit(p, token):
    if p & 1 and token[0] == "dd":
        _, t, x, y = token
        z = (p//2+y) % 4
        a, b = (x-2*z+y) % 4, (x-z) % 4
        if b == 2 and x == 3:
            yield from [("flag",)]*8
        isolated = b & 2 and not ((a | x) & 2)
        v = ((0 if isolated else a & 1) ^ ((b | x) & 1)) | (b & 2)
        yield "di", (t+1) % 7, v, v
    elif token[0] == "ed":
        yield from periodic(p, token)
    else:
        yield from output(p, token)


@lru_cache(maxsize=None)
def rule(i):
    if i not in range(SIZE):
        raise ValueError("phase outside table")
    p, j = divmod(i, BASE)
    return binary(emit(p, ALPHABET[j]))


def scan(tape, phase):
    """Scan a literal binary tape, skipping only runs of zeroes."""
    j = tape.find(b"\1")
    new = []
    while j >= 0:
        slot = (phase+j) % SIZE
        if slot == MARK:
            return None, slot, j
        new.append(rule(slot))
        j = tape.find(b"\1", j+1)
    return b"".join(new), (phase+len(tape)) % SIZE, len(tape)


class Program(Compressed):
    def __init__(self):
        super().__init__()
        self.images = [tuple(INDEX[a] for a in emit(p, b))
                       for p in range(8) for b in ALPHABET]
        self.single = self.np.array([x[0] if len(x) == 1 else -1 for x in self.images],
                                    dtype=self.np.int32)


def initial(row, left, periods):
    if left < 2 or periods < 0:
        raise ValueError("bad support")
    size = left+15*periods+16
    data = [row[i-left]+2*(i in (0, left, left+1)) for i in range(size)]
    return 2 << size.bit_length(), data


def installed(n, g, a, b):
    """Return the actual row and source components, without computing an outcome."""
    row = encode(n, g, a, b)
    return row, initial(row, 6*(read_time(n)+50), n+71)


def replay(bits, ticks=3, backend="auto", *, literal=False):
    """Read bits starting at site -1. Pad on the right from the period-15 row."""
    if any(c not in "01" for c in bits) or ticks < 1:
        raise ValueError("expected binary patch and positive ticks")
    left = 2
    m = max(1, (len(bits)+12)//15)
    tail = "".join(str(line(0, i-1)) for i in range(len(bits), 2+15*m))
    row = Row(bits+tail, -1, "10", PERIOD)
    n, data = initial(row, left, m)
    size = len(data)
    engine = None if literal else Program()
    draw = frame if literal else engine.frame
    length = len if literal else engine.size
    advance = scan if literal else engine.scan
    tape = draw(n, 0, data)
    original = length(tape)
    scans = steps = phase = 0
    for d in range(ticks):
        _, (window,) = sample(row, [(d, -left, size-d)], backend)
        if engine is not None:
            for i, j in enumerate(tape[n+1:n+1+size]):
                op, t, x, y = ALPHABET[j]
                tag = int(i in (d, d+left, d+left+1))
                if (op, t, x >> 1, y) != ("dc", d % 7, tag, x):
                    raise AssertionError(("bad data token", d, i))
                if i >= d and x & 1 != int(window[i-d]):
                    raise AssertionError(("wrong physical data", d, i))
        hit = window[left:left+2] == "01"
        for r in range(3*(n-1)):
            tape, phase, count = advance(tape, phase)
            scans += 1
            steps += count
            if tape is None:
                if not hit or r+1 != 3*(n-1):
                    raise AssertionError(("unexpected mark", d, r))
                return Result(d, scans, steps, True, original, None)
        size += 16
        n *= 2
        if hit or phase or (engine is not None and len(tape) != n+size+2):
            raise AssertionError(("bad frame", d))
    return Result(ticks, scans, steps, False, original, length(tape))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="001")
    parser.add_argument("--ticks", type=int, default=3)
    parser.add_argument("--literal", action="store_true")
    args = parser.parse_args()
    print(replay(args.bits, args.ticks, literal=args.literal))
