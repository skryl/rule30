"""A series of independently programmed signed counts and physical zero tests.

A block can have negative intermediate values. Its endpoint must be
nonnegative to enter the next test. Each shield multiplies the accumulated
age by ten. Build preload_fast and orbit_fast before a physical replay.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_motion as motion
from research.general.complexity.three import Segments
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

flag = motion.flag
tally = flag.tally
trigger = flag.trigger
prime = trigger.prime
Inst = motion.flow.Inst

ADD = tuple(flag.fields("0"+p+"00001101011") for p in ("01", "2"))
AMPLIFY = "32101110010200232"
CLEAR = "00001010210"
LATCH = flag.nor.command.RELAY


@lru_cache(maxsize=4)
def plate(fee, backend="auto"):
    """Prepare a constant test field without any downstream data."""
    if fee < 1:
        raise ValueError("positive age required")
    if not flag.PRELOAD.is_file():
        raise FileNotFoundError("run make preload_fast")
    builder = Segments()
    builder.parts.append(("", trigger.HISTORY*fee))
    for word, pulses in ((CLEAR, 11), (AMPLIFY, 22), (CLEAR, 11)):
        trigger.append_fields(builder, word, pulses)
        builder.append(trigger.RAW, 114, trigger.PRELUDE[::-1])
        trigger.append_fields(builder, "022102", 9)
    trigger.append_fields(builder, "010000", 5)
    builder.parts.append((f"{0x3e28:014b}"*(12*(95+fee)), ""))
    raw = builder.build(backend)
    if len(raw) != 1682+168*(95+fee):
        raise AssertionError("unexpected shield width")
    # Shift by two ticks to expose each literal on the actual initial row.
    v = int(raw, 2)
    for mask in (3, 0):
        v ^= (v << 1) | (v << 2) | mask
    return f"{v % (1 << len(raw)):0{len(raw)}b}"[::-1] + flag.BALANCE


def compare(low, high):
    """Choose one task. Each (minus, plus) pair lists unsigned input names."""
    ops = []
    for b, task in enumerate((low, high)):
        minus, plus = task
        for seq, digit in ((minus, "0"), (plus, "2")):
            charge = "1"*(1+2*b)+digit+"1"*(2-2*b)
            ops.extend(Inst(k, charge, "0011") for k in seq)
    return tuple(ops)


@dataclass(frozen=True)
class Point:
    start: int
    fee: int
    limit: int
    ops: tuple[Inst, ...]

    @property
    def age(self):
        return 10*(95+self.fee)+60

    @property
    def wall(self):
        return self.start+1682+168*(95+self.fee)+994

    def pin(self, i):
        return -(self.wall+5850*i+1323)

    def contact(self, i=0, c=0):
        if abs(c) > i:
            raise ValueError("invalid visit")
        t = 12*self.age-2+4008*i+12*c
        return t, t-self.wall-5850*i


@dataclass(frozen=True)
class Board:
    row: Row
    header: int
    points: tuple[Point, ...]

    def literal(self, j):
        if not 0 <= j < (self.points[0].start-self.header)//232:
            raise ValueError("invalid compact literal")
        return -(self.header+232*j+21)


def schedule(program, size, blocks, tail=()):
    """Compute the cost and all contact locations from program lengths alone."""
    if size < 0:
        raise ValueError("negative count-input size")
    fee = 1+565*program.commands+762*program.capacity+13*size
    start = 36+9586*program.commands+12940*program.capacity+232*size
    limit = program.capacity+size
    for block in (*blocks, tail):
        p = Point(start, fee, limit, tuple(block))
        yield p
        limit = len(p.ops)
        start = p.wall+5850*limit+240
        fee = p.age+14+334*limit


def install(program, values, bits, blocks, tail=(), backend="auto"):
    """Use only literals and program shape. No test result enters this function."""
    binary(bits)
    *ops, terminal = program.opcodes(values)
    if terminal != "?" or len(LATCH) != 240 or any(len(w) != 232 for w in ADD):
        raise ValueError("unexpected initial conventions")
    header = tally.weight.finger.START + "".join(map(tally.weight.block, ops))
    parts = [header, "".join(ADD[int(d)] for d in bits)]
    points = tuple(schedule(program, len(bits), blocks, tail))
    for j, p in enumerate(points):
        parts.append(plate(p.fee, backend))
        for op in p.ops:
            d = values[op.key]
            if d not in (0, 1):
                raise ValueError(f"expected Boolean value for {op.key}")
            parts.append(motion.record(op.charge, op.next_bit, int(d)))
        if j+1 < len(points):
            parts.append(LATCH)
    data = "".join(parts)
    if len(data) != p.wall+5850*len(p.ops):
        raise AssertionError("layout width")
    stock = motion.record(motion.GROW.charge, motion.GROW.next_bit, 0)
    return Board(Row(data[::-1], 1-len(data), left=stock), len(header), points)


@dataclass(frozen=True)
class Stage:
    count: int
    decision: int
    used: int
    balances: tuple[int, ...]


def observe(board, visits=3, backend="auto", at=None):
    """Check physical arrivals and the terminal growth stream in one native run.

    The optional flip is a separate single-intervention trajectory. All
    measurement windows depend on program lengths and capacities only.
    """
    if visits < 1 or (at is not None and not 0 <= at < len(board.points)):
        raise ValueError("invalid visit count or intervention index")
    probes = {}

    def diagonal(key, t, ray, length):
        for i in range(length):
            probes[key, i] = t+i, t+i-ray+1, 2

    last = len(board.points)-1
    for j, p in enumerate(board.points):
        n, t = p.start, 12*p.fee-2
        diagonal(("arrival", j), t, n, 12*p.limit+12)
        diagonal(("clip", j), t+316, n+456, 73)
        diagonal(("amplify", j), t+580, n+872, 119)
        diagonal(("clamp", j), t+764, n+1136, 73)
        diagonal(("register", j), t+1140, n+1682, 72)
        diagonal(("shield", j), p.contact()[0]-720, p.wall-994, 72)
        count = len(p.ops)+(visits if j == last else 0)
        for i in range(count+1):
            for c in range(-i, i+1):
                e, z = p.contact(i, c)
                diagonal(("input", j, i, c), e, e-z, 6)
                probes["pin", j, i, c] = e+9, z-1, 1
                diagonal(("latch", j, i, c), e+168, e-z+240, 12)
            if i < count and j == last:
                e, z = p.contact(i)
                probes["report", i] = e+2499, z-1049, 1

    order = sorted(probes, key=lambda key: probes[key][0])
    flip = None
    if at is not None:
        t, z = board.points[at].contact()
        flip = t+9, z-1
    engine, cells = sample(board.row, [probes[key] for key in order], backend, flip=flip)
    got = dict(zip(order, cells, strict=True))

    def check(key, text):
        for i, need in enumerate(text):
            x, y = got[key, i]
            seen = "2" if x == "1" else y
            if seen != need:
                raise AssertionError((key, i, need, seen))

    stages = []
    previous = None
    for j, p in enumerate(board.points):
        for score in range(p.limit+1):
            pairs = (got[("arrival", j), 12*score+i] for i in range(6))
            if "".join("2" if x == "1" else y for x, y in pairs) != prime.Q[:6]:
                break
        else:
            raise AssertionError("no incoming marker")
        if previous is not None and score != previous[0]:
            raise AssertionError(("balance", j, score, previous))
        label = 0 if previous is None else previous[1]
        check(("arrival", j), prime.Q*score+prime.PATTERNS[2+label])
        b = int(score == 0)
        q = min(5, score)
        phase = prime.PATTERNS[3 if b else 1]
        check(("clip", j), prime.Q*q+phase)
        check(("amplify", j), prime.Q*(q+4*(1-b))+prime.PATTERNS[4])
        check(("clamp", j), prime.Q*(5*(1-b))+phase)
        for name in ("register", "shield"):
            check((name, j), prime.Q*(5*(1-b))+trigger.REGISTER[b])

        balances = [0]
        current = b
        legal = True
        count = len(p.ops)+(visits if j == last else 0)
        for i in range(count+1):
            c = balances[-1]
            check(("input", j, i, c), prime.PATTERNS[2+current][:6])
            if int(got["pin", j, i, c]) != current:
                raise AssertionError(("control", j, i, c, current))
            current ^= int(at == j and i == 0)
            check(("latch", j, i, c), prime.PATTERNS[2+current])
            if i == count:
                break
            if j == last and legal and not (j == at and i == 0):
                if int(got["report", i]) != int(c == 0):
                    raise AssertionError(("periodic zero", j, i, c))
            op = p.ops[i] if i < len(p.ops) else motion.GROW
            idx = 2*current+board.row[p.pin(i)]
            balances.append(c+int(op.charge[idx])-1)
            legal = legal and balances[-1] >= 0
            current = int(op.next_bit[idx])
        if j < last and balances[-1] < 0:
            raise ValueError(f"negative endpoint at block {j}")
        previous = balances[-1], current
        stages.append(Stage(score, b, b ^ int(at == j), tuple(balances)))
    return engine, stages


def replay(program, values, bits, blocks, tail=(), *, visits=3, backend="auto", at=None):
    board = install(program, values, bits, blocks, tail, backend)
    engine, steps = observe(board, visits, backend)
    _, score, _ = tally.weight.execute(program.opcodes(values))
    if steps[0].count != score+bits.count("1"):
        raise AssertionError("first generated count")
    edited = None
    if at is not None:
        _, edited = observe(board, visits, backend, at)
        if edited[:at] != steps[:at] or edited[at].used == steps[at].used:
            raise AssertionError("intervention")
    return engine, steps, edited


def parse(text):
    fields = text.split(",")
    if len(fields) != 3:
        raise ValueError("expected name,charge,next")
    return Inst(*fields)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--term", action="append", nargs=2, metavar=("FORMULA", "WEIGHT"))
    parser.add_argument("--bit", action="append", nargs=2, metavar=("NAME", "VALUE"))
    parser.add_argument("--count-inputs", type=binary, default="1")
    parser.add_argument("--block", action="append", nargs="*", type=parse, metavar="NAME,CHARGE,NEXT")
    parser.add_argument("--tail", nargs="*", type=parse, metavar="NAME,CHARGE,NEXT")
    parser.add_argument("--visits", type=int, default=3)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--schedule", action="store_true", help="print costs without running")
    parser.add_argument("--flip", type=int, help="also reverse this control once")
    args = parser.parse_args()
    program = tally.compile_terms((s, int(w)) for s, w in args.term or ())
    values = {x: int(v) for x, v in args.bit or ()}
    blocks, tail = args.block or (), args.tail or ()
    for j, p in enumerate(schedule(program, len(args.count_inputs), blocks, tail)):
        t, z = p.contact()
        print("test", j, "fee", p.fee, "wall", p.wall, "control tick", t+9, "site", z-1)
    if args.schedule:
        return
    if not flag.EXE.is_file() or not flag.PRELOAD.is_file():
        raise SystemExit("Run make orbit_fast preload_fast")
    engine, stages, edited = replay(program, values, args.count_inputs, blocks, tail,
                                    visits=args.visits, backend=args.backend, at=args.flip)
    print(engine, "test", "natural", "diagnostic" if edited else "")
    for j, stage in enumerate(stages):
        print(j, stage, edited[j] if edited else "")


if __name__ == "__main__":
    main()
