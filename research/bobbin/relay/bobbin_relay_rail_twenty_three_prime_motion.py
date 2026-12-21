"""A generated count decision drives a signed arithmetic stream on Rule 30.

Each instruction stores a four-entry charge table and a four-entry next-bit
table, both in control/data order 00,01,10,11. The periodic supply holds
the control and advances the sum by one exactly when the control is low.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twenty_three_logic_flow as flow
from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_flag as flag
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

WIDTH = 5850
TICKS = 4008
GROW = flow.Inst(None, "2211", "0011")


def raw(tiles):
    words = (flag.nor.prime.FIELDS[int(c)] for c in tiles)
    return "".join(f"{v:0{w}b}"[::-1] for w, v in words)


ENTRY = raw("01000002312"+"0"*7)
EXIT = raw("002110212")


@lru_cache(maxsize=128)
def record(charge, next_bit, data):
    """Precompute the constant two-tick phase of a programmed record."""
    tape = ENTRY+flow.instruction(charge, next_bit, data)+EXIT
    if len(tape) != WIDTH:
        raise ValueError("unexpected record size")
    v = int(tape[::-1], 2)
    for mask in (3, 0):
        v ^= (v << 1) | (v << 2) | mask
    return f"{v % (1 << WIDTH):0{WIDTH}b}"[::-1]


@dataclass(frozen=True)
class Board:
    row: Row
    wall: int
    origin: int
    ops: tuple[flow.Inst, ...]

    def pin(self, j):
        if j < 0:
            raise ValueError("negative operand index")
        return -(self.wall+WIDTH*j+1323)

    def op(self, j):
        return self.ops[j] if j < len(self.ops) else GROW

    def contact(self, j, offset=0):
        if j < 0 or abs(offset) > j:
            raise ValueError("invalid visit or offset")
        t = self.origin+TICKS*j+12*offset
        return t, t-self.wall-WIDTH*j


def install(program, values, bits, ops, backend="auto"):
    """The initial condition uses input literals and constants only."""
    base = flag.install(program, values, bits, "", backend)
    data = [base.row.data[::-1]]
    ops = tuple(ops)
    for o in ops:
        b = values[o.key]
        if b not in (0, 1):
            raise ValueError(f"expected Boolean value for {o.key}")
        data.append(record(o.charge, o.next_bit, int(b)))
    tape = "".join(data)
    tail = record(GROW.charge, GROW.next_bit, 0)
    row = Row(tape[::-1], 1-len(tape), left=tail)
    return Board(row, base.wall, base.origin, ops)


@dataclass(frozen=True)
class Visit:
    balance: int
    control: int
    data: int
    change: int
    result: int


def observe(board, count, *, backend="auto", forced=None):
    """Sample every possible marker time in a single unmodified run.

    With forced=(visit, tick, site), run a separate one-flip diagnostic.
    No input values determine the set of sampled windows.
    """
    if count < 1:
        raise ValueError("positive instruction count required")
    marks = {}

    def diagonal(key, t, z, length):
        for i in range(length):
            marks[key, i] = t+i, z+i+1, 2

    for j in range(count+1):
        t, z = board.contact(j)
        if j < count:
            marks["zero", j] = t+2499, z-1049, 1
        for c in range(-j, j+1):
            t, z = board.contact(j, c)
            diagonal(("arrival", j, c), t, z, 6)
            marks["control", j, c] = t+9, z-1, 1
            if j < count:
                diagonal(("load", j, c), t+228, z-110, 12)
                for gain in range(3):
                    k = 228+12*(302+gain)
                    diagonal(("return", j, c, gain), t+k, z+k-5646, 12)

    order = sorted(marks, key=lambda key: marks[key][0])
    flip = None if forced is None else forced[1:]
    engine, cells = sample(board.row, [marks[key] for key in order], backend, flip=flip)
    got = dict(zip(order, cells, strict=True))

    def trace(key, length=12):
        return "".join("2" if x == "1" else y for x, y in (got[key, i] for i in range(length)))

    c = 0
    visits = []
    nonnegative = True
    for j in range(count+1):
        marker = trace(("arrival", j, c), 6)
        b = int(got["control", j, c])
        if marker != flag.nor.prime.PATTERNS[2+b][:6]:
            raise AssertionError(("marker", j, c, marker, b))
        if visits and visits[-1].result != b:
            raise AssertionError(("handoff", j, c, b))
        if j == count:
            break
        if forced is not None and forced[0] == j:
            b = 1-b
        if not trace(("load", j, c)).startswith(flag.trigger.REGISTER[b]):
            raise AssertionError(("load", j, c, b))
        # A diagnostic at the first gate also starts a fresh legal count
        # trajectory at the next gate. Compare at identical nominal sites.
        readable = forced is None or (forced[0] == 0 and j > 0)
        if readable and nonnegative and int(got["zero", j]) != int(c == 0):
            raise AssertionError(("nominal zero", j, c))
        d = board.row[board.pin(j)]
        o = board.op(j)
        gain = int(o.charge[2*b+d])
        y = int(o.next_bit[2*b+d])
        if not trace(("return", j, c, gain)).startswith(flag.trigger.REGISTER[y]):
            raise AssertionError(("return", j, c, b, d, gain, y))
        visits.append(Visit(c, b, d, gain-1, y))
        c += gain-1
        nonnegative = nonnegative and c >= 0
    return engine, visits


def replay(program, values, bits, ops, *, count=6, backend="auto", at=None):
    if at is not None and not 0 <= at < count:
        raise ValueError("intervention outside replay")
    board = install(program, values, bits, ops, backend)
    engine, visits = observe(board, count, backend=backend)
    _, score, _ = flag.tally.weight.execute(program.opcodes(values))
    if visits[0].control != int(score+bits.count("1") == 0):
        raise AssertionError("initial zero decision")
    edited = None
    if at is not None:
        t, z = board.contact(at, visits[at].balance)
        _, edited = observe(board, count, backend=backend, forced=(at, t+9, z-1))
        if edited[:at] != visits[:at] or edited[at].control == visits[at].control:
            raise AssertionError("intervention")
    return engine, visits, edited


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--term", action="append", nargs=2, metavar=("FORMULA", "WEIGHT"))
    parser.add_argument("--bit", action="append", nargs=2, metavar=("NAME", "VALUE"))
    parser.add_argument("--count-inputs", type=binary, default="0")
    parser.add_argument("--op", action="append", nargs=3, metavar=("NAME", "CHARGE", "NEXT"))
    parser.add_argument("--count", type=int, default=6)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--flip", type=int, help="also reverse the control at this visit")
    args = parser.parse_args()
    if not flag.EXE.is_file() or not flag.PRELOAD.is_file():
        raise SystemExit("Run make orbit_fast preload_fast")
    program = flag.tally.compile_terms((s, int(w)) for s, w in args.term or ())
    values = {x: int(v) for x, v in args.bit or ()}
    ops = tuple(flow.Inst(*item) for item in args.op or ())
    engine, visits, edited = replay(program, values, args.count_inputs, ops,
                                   count=args.count, backend=args.backend, at=args.flip)
    print(engine, "visit", "natural", "diagnostic" if edited else "")
    for j, visit in enumerate(visits):
        print(j, visit, edited[j] if edited else "")


if __name__ == "__main__":
    main()
