"""Unary updates and signed writes to a physical Rule 30 count bank."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow.hidden_tile_follow_bridge import LINK
from research.hidden_tile.follow.hidden_tile_follow_phase import CODE, effective, layers, pair, tick
from research.hidden_tile.follow.hidden_tile_follow_station import install as station
from research.hidden_tile.follow.hidden_tile_follow_unary import PLATES, fields


WIDTH = 12354
OPPOSITE = {"H": "N", "N": "H", "0": "0", "1": "1"}


def reference(t):
    """The entire 2t-cell western part of the idle counter."""
    w = 2*t
    mask = (1 << w)-1
    q = 0
    for i in range(t):
        q = tick(q | (pair(18+i) << w)) & mask
    return f"{q:0{w}b}"[::-1]


def slot(op, enabled, p):
    a = "N" if enabled else "H"
    b = OPPOSITE[op] if enabled else op
    pieces = []
    for label in (a, b):
        for _ in range(2):
            pieces.append(f"{layers(1)[p]:01194b}"[::-1])
            p = (p+13)%34
        pieces.append(f"{fields(label)[p]:03789b}"[::-1])
        p = (p+19)%34
    return "".join(reversed(pieces))


def preload(residue, n):
    return 34*(3-residue+n)+17+90*n


def install(a, b, c, ops, enables, residue=0):
    if len(ops) != len(binary(enables)) or any(op not in PLATES for op in ops):
        raise ValueError("supply one count enable for each H, N, 0, or 1 instruction")
    if residue not in range(4):
        raise ValueError("initial residue must be 0 through 3")
    n = len(ops)
    pieces = [f"{LINK:01193b}"[::-1]+station(a, b, c).data]
    for i, (op, enable) in enumerate(zip(ops, enables, strict=True)):
        pieces.append(slot(op, int(enable), (3+90*i)%34))
    p = (3+90*n)%34
    pieces.append(f"{layers(1)[p]:01194b}"[::-1])
    pieces.append(f"{fields('1')[(p+13)%34]:03789b}"[::-1])
    s = preload(residue, n)
    return Row(reference(s)+"".join(reversed(pieces)), -6720-WIDTH*n-2*s)


def mark(i, tally):
    t = 1909+9260*i-34*tally
    return t, t-2412-WIDTH*i


def _sample(row, probes, backend, flip):
    if backend != "packed" and (backend != "auto" or EXE.is_file()):
        name, rows = sample(row, probes, backend, flip=flip)
        return name, dict(zip(probes, rows, strict=True))
    now = 0
    start = min(row.start, min(x-t for t, x, _ in probes))
    q = int(row.data[::-1], 2) << (row.start-start)
    result = {}
    for key in probes:
        t, x, w = key
        while now < t:
            if flip and now == flip[0]:
                q ^= 1 << (flip[1]-now-start)
            q = tick(q)
            now += 1
        val = (q >> (x-t-start)) % (1 << w)
        result[key] = f"{val:0{w}b}"[::-1]
    return "packed", result


@dataclass(frozen=True)
class Report:
    engine: str
    cells: tuple
    contact: int
    balance: int
    bank_count: int
    output: str


def replay(a, b, c, ops, enables, residue=0, *, flip=None, backend="auto", check_bank=False):
    row = install(a, b, c, ops, enables, residue)
    n = len(ops)
    j = -6720-WIDTH*n
    change = None
    if flip is not None:
        if not 0 <= flip <= n:
            raise ValueError("flip must identify a register sample")
        prior = replay(a, b, c, ops[:flip], enables[:flip], residue, backend=backend)
        change = prior.cells[-1][:2]
    reads = [(*mark(i, k), 1) for i in range(n+1) for k in range(-i, i+1)]
    dates = [5151+9260*n+34*k for k in range(-n, n+1)]
    clocks = [(t, j+t, 20) for t in dates]
    outputs = [(t+7, j+t+1, 3) for t in dates]
    name, cells = _sample(row, sorted(reads+clocks+outputs), backend, change)
    t = next(t for t in dates if effective(int(cells[t, j+t, 20][::-1], 2)) != pair(35+90*n+t))
    if int(cells[t, j+t, 20][::-1], 2) != CODE["low"][1]:
        raise AssertionError("unexpected terminal state")
    history = []
    k = 0
    for i in range(n+1):
        site = mark(i, k)
        bit = int(cells[site+(1,)])
        history.append((*site, bit))
        if i < n and enables[i] == "1":
            k += 1 if bit ^ (i == flip) else -1
    if t+34*k != 5151+9260*n:
        raise AssertionError("terminal pulse disagrees with the sampled register")
    beats = (preload(residue, n)+t)//34
    if check_bank:
        w = 68*beats
        window = (t, j+t-w, w)
        _, bank = _sample(row, [window], backend, change)
        if bank[window] != reference(34*beats):
            raise AssertionError("unbounded counter record differs from its reference")
    return Report(name, tuple(history), t, k, beats, cells[t+7, j+t+1, 3])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for key in "abc":
        parser.add_argument(key, type=int, choices=(0, 1))
    parser.add_argument("ops", help="H hold, N invert, 0 clear, 1 set")
    parser.add_argument("enables", help="one count-enable bit per opcode")
    parser.add_argument("--residue", type=int, choices=range(4), default=0)
    parser.add_argument("--flip", type=int)
    parser.add_argument("--check-bank", action="store_true")
    args = parser.parse_args()
    report = replay(args.a, args.b, args.c, args.ops, args.enables, args.residue,
                    flip=args.flip, check_bank=args.check_bank)
    print(report.engine, "diagnostic" if args.flip is not None else "ordinary orbit")
    for i, (t, x, bit) in enumerate(report.cells):
        suffix = "  flip after reading" if i == args.flip else ""
        print(f"read {i:3d}  tick {t:7d}  site {x:7d}  bit {bit}{suffix}")
    print(f"balance {report.balance}  contact {report.contact}  bank phase {report.bank_count}")
    print(f"at tick {report.contact+7}  nonzero, high, inverted low = {report.output}")
