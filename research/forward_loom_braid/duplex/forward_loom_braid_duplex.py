"""Read two active-low Rule 110 updates from physical Rule 30 cells."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.forward_loom_braid.scan.forward_loom_braid_scan import rule110
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

COMMAND = 891422
SEED = 20952
CODES = (20952, 5936, 25240, 30768, 27480, 6448, 25240, 13360,
         20952, 5936, 8856, 10288, 27480, 6448, 17048, 13360)
SENSITIVITY = 0xA666A626


def board(bits, *, target="", east="", right="0", backend="auto"):
    """Each of n commands supplies the next input bit. Append a zero at the end."""
    n = len(binary(bits))
    if not n:
        raise ValueError("at least one bit required")
    y = 0
    for s in bits[1:]+"0":
        y = _evolve((y << 21) | (COMMAND ^ int(s)), 12)
    tape = preload(binary(target)+word(y, 21*n), 12*n, (0,), backend)
    return Row(tape+word(SEED ^ int(bits[0]), 15)+binary(east), -len(tape), right=right)


def first(i):
    """The answer for bits[i:i+3] lives at this tick and site."""
    return 12*i+38, -9*i-19


def second(i):
    """The answer for bits[i:i+5] lives at this tick and site."""
    return 12*i+57, -9*i-28


def update(bits):
    """Independent reference used to test the physical emissions."""
    return "".join(str(rule110(*map(int, bits[i:i+3]))) for i in range(len(bits)-2))


def invert(raw):
    return raw.translate(str.maketrans("01", "10"))


@dataclass(frozen=True)
class Trace:
    backend: str
    raw_first: str
    raw_second: str

    @property
    def first(self):
        return invert(self.raw_first)

    @property
    def second(self):
        return invert(self.raw_second)


def replay(bits, *, target="", east="", right="0", backend="auto"):
    """Check every command, codeword and physical output on a single orbit."""
    row = board(bits, target=target, east=east, right=right, backend=backend)
    n = len(bits)
    windows = [(12*i, -9*i-21, 36) for i in range(n)]
    windows.append((12*n, -9*n-len(target), len(target)+15))
    windows.extend((*first(i), 1) for i in range(n-2))
    windows.extend((*second(i), 1) for i in range(n-4))
    windows.sort()
    name, cells = sample(row, windows, backend=backend)
    raw = dict(zip(windows, cells))
    padded = "0000"+bits+"0"
    for i in range(n+1):
        data = CODES[int(padded[i:i+4], 2)] ^ int(padded[i+4])
        if i < n:
            command = word(COMMAND ^ int(padded[i+5]), 21)
            observed = raw[12*i, -9*i-21, 36]
        else:
            command = target
            observed = raw[12*n, -9*n-len(target), len(target)+15]
        if observed != command+word(data, 15):
            raise AssertionError(("station", i))
    a = "".join(raw[first(i)+(1,)] for i in range(n-2))
    b = "".join(raw[second(i)+(1,)] for i in range(n-4))
    result = Trace(name, a, b)
    expected = update(bits)
    if result.first != expected or result.second != update(expected):
        raise AssertionError(("output", result))
    return result


@dataclass(frozen=True)
class Intervention:
    tick: int
    site: int
    raw_middle: int
    raw_second: int
    raw_after: int


def pulse(bits, i=0, *, east="", right="0", backend="auto"):
    """Flip the middle first-layer output and inspect the second seven ticks later."""
    if i not in range(len(bits)-4):
        raise ValueError("select an existing five-bit window")
    row = board(bits, east=east, right=right, backend=backend)
    t, j = first(i+1)
    windows = [(t, j, 1), (*second(i), 1)]
    _, base = sample(row, windows, backend=backend)
    _, edited = sample(row, windows, backend=backend, flip=(t, j))
    expected = SENSITIVITY >> int(bits[i:i+5], 2) & 1
    if (int(base[1]) ^ int(edited[1])) != expected:
        raise AssertionError(("pulse", i))
    return Intervention(t, j, int(base[0]), int(base[1]), int(edited[1]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="00101110100110101")
    parser.add_argument("--pulse", type=int, help="flip an intermediate result")
    args = parser.parse_args()
    trace = replay(args.bits)
    print(trace)
    print("Rule 110 once ", trace.first)
    print("Rule 110 twice", trace.second)
    if args.pulse is not None:
        print(pulse(args.bits, args.pulse))


if __name__ == "__main__":
    main()
