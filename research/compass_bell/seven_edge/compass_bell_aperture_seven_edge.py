"""A 67-site disturbance, its every-tick detector and the periodic CTS."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.seven.compass_bell_aperture_seven import WALL
from research.compass_bell.seven_source.compass_bell_aperture_seven_source import (
    ALPHABET, INDEX, SIZE, Compressed, Result, output,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PERIOD = "011110111010110"
STONE = f"{0x320436a0077c657c1:067b}"[::-1]


def line(t, i):
    """At tick t, return the ether bit at site i."""
    return (126, 42, 75, 13, 9, 73, 108, 55, 5, 113, 92, 23, 16, 31, 65)[i % 15] >> (t % 7) & 1


def stripe(bits):
    size = 15*(len(bits)//15+1)
    data = "0"+bits+"".join(str(line(0, i+1)) for i in range(len(bits)+1, size))
    return Row(data, 1, WALL, PERIOD)


def pulse(n):
    """Place just 67 cells, independently of the requested distance."""
    if n <= 0:
        raise ValueError("distance must be positive")
    r = len(STONE) % 15
    return Row(STONE, 15*n+1, WALL, PERIOD[r:]+PERIOD[:r])


@dataclass(frozen=True)
class Report:
    backend: str
    requests: int
    vetoes: int
    first: int | None
    through: int


def replay(n, backend="auto", *, edit=None, silent=False):
    if n < 1 or (edit is not None and edit not in range(10*n)):
        raise ValueError("bad distance or edit index")
    row = stripe("") if silent else pulse(n)
    flip = None if edit is None else (7*edit+6, 2)
    through = 70*n if edit is None else 7*(edit+1)
    device, strings = sample(row, [(t, 0, 3) for t in range(through+1)], backend, flip=flip)
    frames = strings[6:through:7]
    if any(s[1] != "0" for s in frames):
        raise AssertionError("missing request")
    vetoes = sum(s[2] == "1" for s in frames)
    if edit is not None:
        # sample observes before applying the diagnostic write.
        vetoes += 1 if frames[-1][2] == "0" else -1
    first = next((t for t, s in enumerate(strings) if s[:2] == "01"), None)
    take = (not silent and through == 70*n) != (edit is not None)
    if first != (through if take else None) or vetoes != len(frames)-int(take):
        raise AssertionError((first, through, vetoes))
    return Report(device, len(frames), vetoes, first, through)


def emit(p, a):
    """Reuse the original scanner. Only the final test and tail differ."""
    if p & 1 and a[0] == "ed":
        t = (a[1]+1) % 7
        for i in range(16):
            v = line(t, i)
            yield "di", t, v, v
        yield "ei", t, p
    elif p & 1 and a[0] == "dd":
        _, t, x, y = a
        b = (x-p//2-y) % 4
        if t == 6 and b == 2 and not (x & 1):
            yield from [("flag",)]*8
        for token in output(p, a):
            if token[0] != "flag":
                yield token
    else:
        yield from output(p, a)


class Program(Compressed):
    def __init__(self):
        super().__init__()
        self.images = [tuple(INDEX[a] for a in emit(p, b))
                       for p in range(8) for b in ALPHABET]
        self.single = self.np.array([x[0] if len(x) == 1 else -1 for x in self.images],
                                    dtype=self.np.int32)
        assert len(self.images) == SIZE


def source(bits, ticks=7, backend="auto"):
    """Run all three scans of every binary tag round. Requires NumPy."""
    row = stripe(bits)
    p = Program()
    size = len(row.data)+15
    n = 2 << size.bit_length()
    tape = p.frame(n, 0, [row[1+i]+2*(i == 0) for i in range(size)])
    length = p.size(tape)
    phase = scans = steps = 0
    for d in range(ticks):
        _, (window,) = sample(row, [(d, 1, size-d)], backend)
        symbols = tape[n+1:n+1+size]
        for i, j in enumerate(symbols):
            op, t, x, y = ALPHABET[j]
            if (op, t, x >> 1, y) != ("dc", d % 7, int(i == d), x):
                raise AssertionError(("bad data token", d, i))
            if i >= d and x & 1 != int(window[i-d]):
                raise AssertionError(("wrong physical data", d, i))
        hit = d % 7 == 6 and window[:2] == "00"
        for r in range(3*(n-1)):
            tape, phase, count = p.scan(tape, phase)
            scans += 1
            steps += count
            if tape is None:
                if not hit or r+1 != 3*(n-1):
                    raise AssertionError(("unexpected mark", d, r))
                return Result(d+1, scans, steps, True, length, None)
        size += 16
        n *= 2
        if hit or phase or len(tape) != n+size+2:
            raise AssertionError(("bad frame", d))
    return Result(ticks, scans, steps, False, length, p.size(tape))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="?", default=20)
    parser.add_argument("--silent", action="store_true")
    parser.add_argument("--edit", type=int)
    parser.add_argument("--source", help="run seven CTS updates for raw data at site 2")
    args = parser.parse_args()
    print(source(args.source) if args.source is not None else
          replay(args.n, edit=args.edit, silent=args.silent))
