"""Arbitrary Boolean lookup on a growing score clipped to twelve.

Each table has thirteen entries in increasing score order. Entry twelve
covers the entire remaining tail. Every board is built before replay
using only the literal data and the static program. A separate optional
diagnostic flips the physical control exactly once.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_range as twelve
from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_cascade as cascade
from research.general.complexity.three import Segments
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

flag = cascade.flag
trigger = flag.trigger
prime = trigger.prime
Inst = cascade.Inst
PAY, DEBIT, IDLE = "30010000", "0030000", "4010000"
CLEAR = "040400"
EMIT = "02010000100020212", "000030120020212"


def compile_table(table):
    """Prepend each normalized bit by a jump to its nearest match."""
    if len(table) != 13 or set(table)-set("01"):
        raise ValueError("a table must have thirteen binary entries")
    hit = [0, 1]
    code = []
    for digit in table[:0:-1]:
        b = int(digit != table[0])
        code.append(hit[b])
        hit[b] = 0
        hit[1-b] += 1
    code.append(hit[0])
    return tuple(reversed(code))


def apply(table, score):
    if score < 0:
        raise ValueError("negative score")
    for r in compile_table(table):
        score = min(12, score)-1 if score else r
    return score ^ int(table[0])


@lru_cache(maxsize=4)
def plate(table, fee, backend="auto"):
    """Prepare the constant section. One shield covers all fourteen triggers."""
    code = compile_table(table)
    if fee < 1:
        raise ValueError("positive age required")
    if not flag.PRELOAD.is_file():
        raise FileNotFoundError("run make preload_fast")
    builder = Segments()
    builder.parts.append(("", trigger.HISTORY*(fee+10)))
    for r in code:
        twelve.append_trigger(builder)
        trigger.append_fields(builder, PAY*r+DEBIT, 8*r+8)
    twelve.append_trigger(builder)
    for _ in range(13-sum(code)):
        trigger.append_fields(builder, IDLE, 8)
    k = 575+fee
    # Segments stores binary words most significant bit first.
    builder.parts.append((f"{0x3e28:014b}"*4+f"{0xf8ba8:020b}"*(3*k), ""))
    raw = builder.build(backend)
    if len(raw) != 9992+60*k+56:
        raise AssertionError("table and shield width")
    v = int(raw, 2)
    for mask in (3, 0):
        v ^= (v << 1) | (v << 2) | mask
    tape = f"{v % (1 << len(raw)):0{len(raw)}b}"[::-1]
    return flag.fields(CLEAR)+tape+flag.fields(EMIT[int(table[0])])


@dataclass(frozen=True)
class Point(cascade.Point):
    table: str

    @property
    def age(self):
        return 4*(575+self.fee)+23

    @property
    def wall(self):
        return self.start+45064+60*self.fee

    def sites(self):
        """Incoming score, jump results, final register and shield output."""
        t, n = 12*self.fee-2, self.start
        yield t, n, self.limit
        t, n = t+120, n+180
        yield t, n, self.limit
        for r in compile_table(self.table):
            t, n = t+402+96*r, n+582+152*r
            yield t, n, 12
        yield t+306, n+450, 1
        yield self.contact()[0]-276, self.wall-392, 1
        yield self.contact()[0]-240, self.wall-336, 1


def schedule(program, size, instructions):
    """Each instruction consists of a table and a following signed block."""
    head = next(cascade.schedule(program, size, ()))
    start, fee, limit = head.start, head.fee, head.limit
    for table, block in instructions:
        compile_table(table)
        p = Point(start, fee, limit, tuple(block), table)
        yield p
        limit = len(p.ops)
        start = p.wall+5850*limit+240
        fee = p.age+14+334*limit


def install(program, values, bits, instructions, backend="auto"):
    binary(bits)
    *ops, terminal = program.opcodes(values)
    if terminal != "?":
        raise ValueError("unexpected terminal")
    header = cascade.tally.weight.finger.START + "".join(map(cascade.tally.weight.block, ops))
    parts = [header, "".join(cascade.ADD[int(d)] for d in bits)]
    points = tuple(schedule(program, len(bits), instructions))
    if not points:
        raise ValueError("supply at least one table")
    for j, p in enumerate(points):
        parts.append(plate(p.table, p.fee, backend))
        for op in p.ops:
            d = values[op.key]
            if d not in (0, 1):
                raise ValueError(f"expected Boolean value for {op.key}")
            parts.append(cascade.motion.record(op.charge, op.next_bit, int(d)))
        if j+1 < len(points):
            parts.append(cascade.LATCH)
    data = "".join(parts)
    if len(data) != p.wall+5850*len(p.ops):
        raise AssertionError("layout width")
    grow = cascade.motion.GROW
    stock = cascade.motion.record(grow.charge, grow.next_bit, 0)
    return cascade.Board(Row(data[::-1], 1-len(data), left=stock), len(header), points)


def observe(board, visits=2, backend="auto", at=None):
    """Check all jump outputs and every subsequent physical control."""
    if visits < 1 or (at is not None and not 0 <= at < len(board.points)):
        raise ValueError("invalid visit count or intervention index")
    probes = {}
    last = len(board.points)-1
    for j, p in enumerate(board.points):
        for u, (t, n, limit) in enumerate(p.sites()):
            for i in range(12*limit+13):
                probes["score", j, u, i] = t+i, t+i-n+1, 2
        count = len(p.ops)+(visits if j == last else 0)
        for i in range(count+1):
            for c in range(-i, i+1):
                t, z = p.contact(i, c)
                probes["bit", j, i, c] = t+9, z-1, 1
                for u in range(12):
                    probes["latch", j, i, c, u] = t+168+u, z-71+u, 2
            if i < count and j == last:
                t, z = p.contact(i)
                probes["zero", i] = t+2499, z-1049, 1
    order = sorted(probes, key=lambda key: probes[key][0])
    flip = None
    if at is not None:
        t, z = board.points[at].contact()
        flip = t+9, z-1
    engine, cells = sample(board.row, [probes[key] for key in order], backend, flip=flip)
    got = dict(zip(order, cells, strict=True))

    def trits(key, length):
        return "".join("2" if a == "1" else b for a, b in
                       (got[key+(i,)] for i in range(length)))

    stages = []
    label = 0
    for j, p in enumerate(board.points):
        src = trits(("score", j, 0), 12*p.limit+12)
        score = 0
        while src.startswith(prime.Q):
            src = src[12:]
            score += 1
        if not src.startswith(prime.PATTERNS[2+label]):
            raise AssertionError(("arrival", j, score, label, src[:12]))
        if j and score != balances[-1]:
            raise AssertionError(("generated count", j, score, balances))
        k = score
        states = [(k, 0)]
        for r in compile_table(p.table):
            k = min(12, k)-1 if k else r
            states.append((k, 0))
        states.extend([(k, 1-k)]*3)
        for u, (v, marker) in enumerate(states, 1):
            mark = "2002020001220" if u == 16 and not marker else trigger.REGISTER[marker]
            expected = prime.Q*v+mark
            observed = trits(("score", j, u), len(expected))
            if expected != observed:
                raise AssertionError(("physical jump", j, u, v, marker, observed))
        b = int(p.table[min(score, 12)])
        if k != b ^ int(p.table[0]):
            raise AssertionError(("decoded result", j, k, b))
        balances, label, legal = [0], b, True
        count = len(p.ops)+(visits if j == last else 0)
        for i in range(count+1):
            c = balances[-1]
            if int(got["bit", j, i, c]) != label:
                raise AssertionError(("control", j, i, c, label))
            label ^= int(at == j and i == 0)
            if not trits(("latch", j, i, c), 12).startswith(prime.PATTERNS[2+label]):
                raise AssertionError(("latch", j, i, c, label))
            if i == count:
                break
            if j == last and legal and not (j == at and i == 0):
                if int(got["zero", i]) != int(c == 0):
                    raise AssertionError(("zero", i, c))
            op = p.ops[i] if i < len(p.ops) else cascade.motion.GROW
            idx = 2*label+board.row[p.pin(i)]
            balances.append(c+int(op.charge[idx])-1)
            legal = legal and balances[-1] >= 0
            label = int(op.next_bit[idx])
        if j < last and balances[-1] < 0:
            raise ValueError(f"negative endpoint at block {j}")
        stages.append(cascade.Stage(score, b, b ^ int(at == j), tuple(balances)))
    return engine, stages


def replay(program, values, bits, instructions, *, visits=2, backend="auto", at=None):
    board = install(program, values, bits, instructions, backend)
    engine, stages = observe(board, visits, backend)
    _, score, _ = cascade.tally.weight.execute(program.opcodes(values))
    if stages[0].count != score+bits.count("1"):
        raise AssertionError("first generated count")
    edited = None
    if at is not None:
        _, edited = observe(board, visits, backend, at)
        if edited[:at] != stages[:at] or edited[at].used == stages[at].used:
            raise AssertionError("intervention")
    return engine, stages, edited


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--term", action="append", nargs=2, metavar=("FORMULA", "WEIGHT"))
    parser.add_argument("--bit", action="append", nargs=2, metavar=("NAME", "VALUE"))
    parser.add_argument("--count-inputs", type=binary, default="1100")
    parser.add_argument("--table", action="append", nargs="+", metavar="FIELD",
                        help="thirteen bits then optional name,charge,next operations")
    parser.add_argument("--visits", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--schedule", action="store_true", help="print costs without running")
    parser.add_argument("--flip", type=int, help="also reverse this control once")
    args = parser.parse_args()
    program = cascade.tally.compile_terms((s, int(w)) for s, w in args.term or ())
    values = {x: int(v) for x, v in args.bit or ()}
    instructions = [(t, tuple(map(cascade.parse, ops))) for t, *ops in
                    (args.table or [("0010011001010",)])]
    for j, p in enumerate(schedule(program, len(args.count_inputs), instructions)):
        t, z = p.contact()
        print("table", j, p.table, "wall", p.wall, "control tick", t+9, "site", z-1)
    if args.schedule:
        return
    if not flag.EXE.is_file() or not flag.PRELOAD.is_file():
        raise SystemExit("Run make orbit_fast preload_fast")
    engine, stages, edited = replay(program, values, args.count_inputs, instructions,
                                    visits=args.visits, backend=args.backend, at=args.flip)
    print(engine, "table", "natural", "diagnostic" if edited else "")
    for j, stage in enumerate(stages):
        print(j, stage, edited[j] if edited else "")


if __name__ == "__main__":
    main()
