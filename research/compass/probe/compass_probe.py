"""Replay left-moving scans, three-way writes and delayed controlled XOR."""
import argparse
from dataclasses import dataclass
from itertools import product

from research.compass.four_signed.compass_four_signed import inverse
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row, binary


PERIOD = 32
LEFT = "11001"
HEADER = f"{0x739:013b}"[::-1]


def loc(d):
    return -14-d


def label(d):
    return int(LEFT[d % 5])


def wait(d):
    return 10*(d//20)


def route(d, a, b, c):
    if a != b:
        return 2
    return 3 if c == (loc(d) % 5 in (1, 4)) else 4


def encode(bits=""):
    """Bits are differences from the reference, nearest the header first."""
    size = 5*len(binary(bits))
    data = [str(label(i) ^ int(b)) for i, b in enumerate(bits.ljust(size, "0"))]
    return Row("".join(reversed(data)) + HEADER, -13-size, left=LEFT)


def program(s, u, b, c):
    if not 0 <= s < u or b not in (0, 1) or c not in (0, 1):
        raise ValueError("expected two ordered addresses and two bits")
    return "0"*s + str(int(b)) + "0"*(u-s-1) + str(int(c))


def load(n, d, delta, old, suffix="", backend="auto"):
    """Invert the desired finite launch prefix exactly, with blank right input."""
    if min(n, d) < 0 or delta not in (2, 3, 4) or old not in (0, 1):
        raise ValueError("expected a valid launch, depth, offset and target bit")
    a = 1-label(d)
    controls = [a, (1-a) if delta == 2 else a]
    if delta >= 3:
        controls.append(int((loc(d) % 5 in (1, 4)) == (delta == 3)))
    if delta == 4:
        controls.append(0)
    raw = "".join(str(label(i)) for i in range(d))
    raw += "".join(map(str, controls)) + str(int(old)) + binary(suffix)
    prefix = inverse(PERIOD*n, raw[::-1]+HEADER, backend)
    if prefix[-13:] != HEADER:
        raise AssertionError("unexpected initial header")
    return "".join(str(int(v) ^ label(i)) for i, v in enumerate(prefix[:-13][::-1]))


@dataclass(frozen=True)
class Scan:
    launch: int
    depth: int
    target: int
    cells: str

    @property
    def tick(self):
        return PERIOD*self.launch + wait(self.depth)

    @property
    def written(self):
        return 1-int(self.cells[self.target-self.depth])


def predict(bits, n):
    """Independent packed calculation on increasingly wide moving prefixes."""
    if n < 0:
        raise ValueError("expected a nonnegative launch")
    row = encode(bits)
    width = 32
    while True:
        word = int(cone(row, loc(width-1), 0)[::-1], 2)
        base = int(cone(encode(), loc(width-1), 0)[::-1], 2)
        for _ in range(n*PERIOD):
            word ^= (word >> 1) | (word >> 2)
        d = width-(word ^ base).bit_length()
        if d < 0:
            raise AssertionError("header did not return")
        if d+5 <= width:
            break
        if d == width and width >= len(bits)+2*n*PERIOD+5:
            return None
        width *= 2
    cells = f"{(word >> (width-d-5)) & 31:05b}"
    return Scan(n, d, d+route(d, *map(int, cells[:3])), cells)


def replay(bits, launches, backend="auto"):
    """Observe all earlier 20-cell blocks and the complete physical passage."""
    scans = [predict(bits, n) for n in launches]
    windows = []
    for scan in scans:
        if scan is None:
            raise ValueError("the empty launch has no contact")
        n, d = scan.launch, scan.depth
        t = PERIOD*n
        windows.append((t, t-13, 13, ("header", n)))
        for k in range(d//20+1):
            windows.append((t+10*k, t-14-10*k-19, 20, ("block", n, k)))
        for tag, at in (("initial", t), ("read", scan.tick),
                        ("write", scan.tick+5), ("reuse", scan.tick+10)):
            windows.append((at, at+loc(d)-4, 5, (tag, n)))
    windows.sort()
    _, output = sample(encode(bits), [w[:3] for w in windows], backend)
    got = {w[3]: word for w, word in zip(windows, output)}
    for scan in scans:
        n, d, s = scan.launch, scan.depth, scan.target
        if got["header", n] != HEADER or got["initial", n][::-1] != scan.cells:
            raise AssertionError(("initial", scan))
        stream = "".join(got["block", n, k][::-1] for k in range(d//20+1))
        expected = LEFT*(1+d//20)*4
        first = next((i for i, (x, y) in enumerate(zip(stream, expected)) if x != y), None)
        if first != d:
            raise AssertionError(("contact", first, scan))
        read, write, reuse = (got[tag, n][::-1] for tag in ("read", "write", "reuse"))
        delta = s-d
        if (read[:delta+1] != scan.cells[:delta+1] or
                route(d, *map(int, read[:3])) != delta or
                write[:delta] != read[:delta] or int(write[delta]) != scan.written or
                reuse[delta] != read[delta]):
            raise AssertionError(("pass", scan, read, write, reuse))
    return scans


@dataclass(frozen=True)
class Transfer:
    early: Scan
    late: Scan
    receiver: int
    table: tuple
    diagnostic: int


def transfer(n=14, m=32, repeats=1, backend="auto"):
    """One earlier write and independent later target, with all four settings."""
    if n <= 0 or m <= n or repeats < 1:
        raise ValueError("expected two increasing positive launches and a repeat count")
    first, later = replay("", (n, m), backend)
    s = first.target
    if later.depth <= s+4 or first.tick+5 >= PERIOD*m:
        raise ValueError("the second launch must reach beyond the first write and four neighbors")
    changed = predict("0"*s+"1", m)
    if changed.depth != s:
        raise AssertionError("the new pulse missed the written position")
    u = changed.target
    table = []
    for b, c in product(range(2), repeat=2):
        bits = program(s, u, b, c)
        before, after = replay(bits, (n, m), backend)
        if ((before.depth, before.target) != (first.depth, s) or
                before.written != first.written ^ b):
            raise AssertionError(("source", b, c, before))
        if after.depth != (s if b else u if c else later.depth):
            raise AssertionError(("address", b, c, after))
        if b and after.target != u:
            raise AssertionError(("receiver", b, c, after))
        windows = []
        for k in range(repeats):
            t = PERIOD*(m+(2 << u)*k)+wait(s)
            windows.extend([(t, t+loc(u), u-s+1), (t+5, t+5+loc(u), 1)])
        _, cells = sample(encode(bits), windows, backend)
        if cells != cells[:2]*repeats:
            raise AssertionError(("repeat", b, c, cells))
        old, new = int(cells[0][0]), int(cells[1])
        if int(cells[0][-1]) != label(s) ^ b or new != old ^ before.written ^ first.written:
            raise AssertionError(("xor", before, after, old, new))
        table.append((before.written, old, new, after.depth, after.target))
    if len(set(r[:2] for r in table)) != 4:
        raise AssertionError("operands are not independent")

    # Separate intervention, complement only the earlier written cell.
    tick = first.tick+5
    t = PERIOD*m+wait(s)
    windows = [(t, t+loc(s)-4, 5), (t+5, t+5+loc(s)-4, 5)]
    _, original = sample(encode(), windows, backend)
    _, altered = sample(encode(), windows, backend, flip=(tick, tick+loc(s)))
    delta = route(s, *map(int, altered[0][::-1][:3]))
    if (original[0] != original[1] or original[0][-1] == altered[0][-1] or
            altered[0][::-1][delta] == altered[1][::-1][delta]):
        raise AssertionError(("diagnostic", original, altered))
    return Transfer(first, later, u, tuple(sorted(table)), s+delta)


def nand_input(d, a, b, f):
    """Set the logical inputs and choose E,F for the delayed output phase."""
    if d < 0 or any(v not in (0, 1) for v in (a, b, f)):
        raise ValueError("expected nonnegative depth and three bits")
    controls = [label(d) ^ a, b, int(loc(d) % 5 in (1, 4))]
    bits = "0"*d+"1"+"".join(str(label(d+i) ^ v) for i, v in enumerate(controls, 1))
    for desired in (0, f):
        packed = int(cone(encode(bits), loc(len(bits)), 0)[::-1], 2)
        for _ in range(wait(d)+5):
            packed ^= (packed >> 1) | (packed >> 2)
        bits += str((packed & 1) ^ desired)
    return bits


def nand(d, a, b, f, repeats=1, backend="auto"):
    if repeats < 1:
        raise ValueError("expected a positive repeat count")
    row = encode(nand_input(d, a, b, f))
    tick = wait(d)+5
    windows = [(tick-5, tick-5+loc(d+3), 4)]
    for k in range(repeats):
        t = tick + k*(PERIOD << (d+6))
        windows.extend([(t, t+loc(d+5), 3), (t+1, t+1+loc(d+5), 1)])
    expected = 1-(a & b)
    _, cells = sample(row, windows, backend)
    preset, right, left, marker = map(int, cells[0])
    if (int(left == marker), right, preset) != (a, b, int(loc(d) % 5 in (1, 4))):
        raise AssertionError(("controls", cells[0]))
    if cells[1:] != [f"{f}0{expected}", str(f ^ expected)]*repeats:
        raise AssertionError(("NAND", cells))
    # This separate run changes only the completed NAND.
    _, edited = sample(row, windows, backend, flip=(tick, tick+loc(d+3)))
    opposite = 1-expected
    if (edited[2] != str(f ^ opposite) or
            edited[3:] != [f"{f}0{opposite}", str(f ^ opposite)]*(repeats-1)):
        raise AssertionError(("changed NAND", edited))
    return expected, f ^ expected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=14)
    parser.add_argument("--second", type=int, default=32)
    parser.add_argument("--repeats", type=int, default=2)
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "scalar", "avx2", "avx512", "python"])
    args = parser.parse_args()
    run = transfer(args.first, args.second, args.repeats, args.backend)
    print("First write", run.early.target, "at tick", run.early.tick+5)
    print("Receiver", run.receiver, "controlled at tick",
          PERIOD*args.second+wait(run.early.target)+5)
    print("write   old   new   later depth   later target")
    for w, old, new, depth, target in run.table:
        print(f"{w:5d} {old:5d} {new:5d} {depth:13d} {target:14d}")
    print("Separate one-site diagnostic toggled address", run.diagnostic)
