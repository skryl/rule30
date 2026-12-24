"""Independent pulse timing, one live bit, then a free-running five-tick toggle."""

from dataclasses import dataclass

from research.general.orbits.orbits import EXE, rewind_moving, sample
from research.general.rule30.rule30 import Row


WALL = f"{0x7a6:014b}"[::-1]
LEAD = f"{0x2a7c:014b}"[::-1]


@dataclass(frozen=True)
class Cell:
    a: int
    b: int
    mode: int
    flag: int

    def __post_init__(self):
        if min(self.a, self.b) < 0 or {self.mode, self.flag} - {0, 1}:
            raise ValueError("expected two nonnegative counts and binary settings")

    def digits(self):
        slots = ["00000000"] * (2*(self.a+self.b+1))
        slots[2*self.a] = ("00230000", "00213000")[self.mode]
        slots[2*self.b+1] = ("00113000", "00111300")[self.flag]
        return "".join(slots)

    def reference(self, q):
        return 1-self.flag if self.a <= self.b else q ^ self.mode ^ self.flag


def compare(a, b):
    return Cell(a, b, 0, 0)


def write(c, d, r):
    return Cell(c, d, 1, 1-r)


def complete(cells):
    cells = tuple(cells)
    t = sum(16*(c.a+c.b+1) for c in cells)
    return cells + (Cell(1, 0, 0, 0),)*((2*(len(cells)+4*t)) % 7)


def previous(digits, future, backend):
    """Two overwritten sites make the next pair. Undo the rest from right to left."""
    bits = future[2:]
    west = digits.translate(str.maketrans("0123", "0011"))
    east = digits.translate(str.maketrans("0123", "0101"))
    if backend != "python" and len(future) >= 16384 and EXE.is_file():
        earlier = rewind_moving(west, east, bits, len(future)-1, backend)
        return east[0]+earlier[::-1]
    if backend != "python":
        # A column packs the history of one ray, earliest bit low.
        # Invert two neighbouring histories to obtain the next column.
        u, v = int(east[::-1], 2), int(west[::-1], 2)
        high = 1 << len(digits)
        data = bytearray()
        for k in range(len(future)):
            data.append(48+(u & 1))
            if k < len(bits) and bits[k] == "1":
                u |= high
            u, v = v, ((u >> 1) ^ (u | v)) & (high-1)
        return data.decode()
    row = bytearray(map(int, bits))
    for value in map(int, reversed(digits)):
        prev = bytearray((value & 1, value >> 1))
        for bit in row[:len(bits)]:
            prev.append(bit ^ (prev[-1] | prev[-2]))
        row = prev
    return "".join(map(str, row))


def compile_tape(cells, backend="auto"):
    """Compile without access to the input bit or the logical update."""
    code = [c.digits() for c in complete(cells)]
    duration = sum(map(len, code))
    width = 14*((14+15*duration+13)//14)
    tape = LEAD + WALL*(1+width//14)
    prefixes = [tape[:42]]
    for digits in reversed(code):
        tape = previous(digits, tape, backend)
        prefixes.append(tape[:42])
    if tape[width:] != WALL*2:
        raise AssertionError("incorrect wall phase")
    return tape[:width][::-1], prefixes[::-1]


def layout(cells, q, backend="auto"):
    if q not in (0, 1):
        raise ValueError("expected one input bit")
    body, _ = compile_tape(cells, backend)
    return Row(body+str(int(q))+"1", 1-len(body), left=WALL)


def replay(cells, q, cycles=24, backend="auto"):
    cells = tuple(cells)
    if q not in (0, 1) or cycles < 0:
        raise ValueError("expected a bit and nonnegative cycle count")
    body, prefixes = compile_tape(cells, backend)
    row = Row(body+str(int(q))+"1", 1-len(body), left=WALL)
    t, j = 0, 0
    checks = []
    stages = complete(cells)
    outputs = []
    for c, prefix in zip(stages, prefixes[:-1], strict=True):
        checks.append(((t, j-t-41, 44), prefix[::-1]+str(int(q))+"1"))
        for digit in c.digits():
            checks.append(((t, j-t-1, 2), f"{int(digit):02b}"))
            t += 1
        q = c.reference(q)
        j += 2
        outputs.append(q)
    for m in range(cycles+1):
        tick = t+5*m
        checks.append(((tick, j+2*m-tick-41, 44), prefixes[-1][::-1]+str(q ^ (m % 2))+"1"))
    engine, observed = sample(row, [window for window, _ in checks], backend)
    for (window, bits), actual in zip(checks, observed, strict=True):
        if bits != actual:
            raise AssertionError((window, bits, actual))
    return engine, t, tuple(outputs[:len(cells)])


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for a, b in ((74, 53), (53, 74)):
        program = (compare(a, b), write(71, 55, 1), write(52, 51, 0))
        name, duration, values = replay(program, 0, cycles=200, backend=args.backend)
        print(f"{name}  A={a}  B={b}  outputs={values}  stages={duration} ticks  tail=200 cycles")
