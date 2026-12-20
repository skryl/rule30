"""A pulse counter with one literal operand per 168-tick instruction.

The arithmetic changes the low bit, which controls subsequent commands.
The compiled row needs no callbacks. Its final nonzero flag is site zero.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twenty_three_write import CODE, HEAD, field
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


# x denotes the single-pin tile. A and B below are 14- and 20-ray fields.
CODES = {
    "A": "10212x20000",      # N += a
    "S": "1110x10020000",    # N -= a (requires N >= a)
    "E": "1x1210020000",     # N += 2 if N even and a=0
    "O": "10x120210000",     # N += 2 if N odd and a=0
    "W": "110x20200010",     # Replace low digit with a
    "V": "10101x1020000",    # OR low digit with a
}
TILES = {"0": field("0"), "1": field("1"), "2": f"{CODE[1]:034b}"[::-1],
         "3": f"{CODE[0]:034b}"[::-1]}
HEADER = f"{HEAD[0]:016b}"[::-1]+field("0000")


def tiles(seq):
    return "".join(TILES[c] for c in seq)


def record(code, a):
    return tiles(CODES[code].replace("x", "3" if a else "2"))


def date(m):
    return 33+168*m


def center(m):
    return 39+78*m


def contact(m, j, r=0):
    """Contact after j commands at pair index r. The end bit follows by (4,4)."""
    if not 0 <= j <= m or r < 0:
        raise ValueError("invalid command number or pair index")
    return date(j)+12*r, 78*(m-j)+12*r


def pin(program, j):
    if not 0 <= j < len(program):
        raise IndexError(j)
    pre, _ = CODES[program[j]].split("x")
    return center(len(program))-(72+246*j+len(tiles(pre))+17)


@dataclass(frozen=True)
class Layout:
    program: str
    template: str
    pins: tuple[int, ...]

    def load(self, bits: str) -> Row:
        if len(binary(bits)) != len(self.pins):
            raise ValueError("expected one binary operand per instruction")
        t = date(len(self.program))
        data = bytearray(self.template, "ascii")
        for site, digit in zip(self.pins, bits.encode(), strict=True):
            data[t+site] = digit
        return Row(data.decode(), -t)


@lru_cache(maxsize=16)
def layout(program: str) -> Layout:
    if set(program)-CODES.keys():
        raise ValueError("unknown command")
    m = len(program)
    raw = HEADER+"".join(record(cmd, 0) for cmd in program)
    if len(raw) != 72+246*m:
        raise RuntimeError("inconsistent record lengths")
    width = len(raw)+1
    x = int(raw[::-1], 2)
    for _ in range(8):
        x ^= (x << 1) | (x << 2)
    template = f"{x % (1 << width):0{width}b}"
    pins = tuple(pin(program, j) for j in range(m))
    if any(template[date(m)+site] != "0" for site in pins):
        raise RuntimeError("nonzero template pin")
    return Layout(program, template, pins)


def answer(row: Row, m: int, *, backend="auto"):
    """The single-cell output. The program must be legal, including every subtraction."""
    engine, (bit,) = sample(row, [(date(m), 0, 1)], backend)
    return engine, int(bit)


@dataclass(frozen=True)
class Visit:
    tick: int
    site: int
    positive: int
    value: int


def observe(row: Row, m: int, *, backend="auto", flip=None):
    """Optional diagnostic. Decode every counter value from the measured pairs alone."""
    if m < 0:
        raise ValueError("negative length")
    cells = set()
    # N grows by at most two per stage. The stopping pair index is N // 2.
    for j in range(m+1):
        for r in range(j+1):
            t, z = contact(m, j, r)
            cells.add((t, z))
            cells.add((t+4, z+4))
    order = sorted(cells)
    engine, raw = sample(row, ((t, z, 1) for t, z in order), backend, flip=flip)
    data = dict(zip(order, raw, strict=True))
    trace = []
    for j in range(m+1):
        start = contact(m, j)
        for r in range(j+1):
            t, z = contact(m, j, r)
            if data[t+4, z+4] == "1":
                trace.append(Visit(*start, int(data[start]), 2*r+int(data[t, z])))
                break
        else:
            raise RuntimeError(f"no end marker at stage {j}")
    return engine, trace


def expected(program: str, bits: str):
    """Independent reference, used only for checking a completed replay."""
    n = 0
    yield n
    for cmd, digit in zip(program, binary(bits), strict=True):
        a = int(digit)
        if cmd == "A":
            n += a
        elif cmd == "S":
            if n < a:
                raise ValueError("subtraction from zero is outside the instruction contract")
            n -= a
        elif cmd in "EO":
            if n % 2 == int(cmd == "O") and a == 0:
                n += 2
        elif cmd == "W":
            n = n-n%2+a
        elif cmd == "V":
            n |= a
        else:
            raise ValueError("unknown command")
        yield n


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("program", nargs="?", default="AAEOAOESSS")
    ap.add_argument("bits", nargs="?", default="1100100111")
    ap.add_argument("--backend", default="auto")
    opt = ap.parse_args()
    row = layout(opt.program).load(opt.bits)
    runner, trace = observe(row, len(opt.program), backend=opt.backend)
    want = list(expected(opt.program, opt.bits))
    if [v.value for v in trace] != want or any(v.positive != int(v.value > 0) for v in trace):
        raise RuntimeError("counter mismatch")
    print("runner", runner, "sites", len(row.data))
    print("command  operand  tick  site  nonzero  measured count")
    for j, v in enumerate(trace):
        cmd = opt.program[j-1] if j else "-"
        digit = opt.bits[j-1] if j else "-"
        print(f"{cmd:>7}  {digit:>7}  {v.tick:>4}  {v.site:>4}  {v.positive:>7}  {v.value:>14}")


if __name__ == "__main__":
    main()
