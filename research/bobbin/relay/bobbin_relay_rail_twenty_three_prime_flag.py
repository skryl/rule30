"""Turn an unbounded generated pulse count into the next physical NOR control.

The count is tested destructively. Every sample location depends only on
the program shape. One separate diagnostic can flip the control once.
Build preload_fast and orbit_fast to run the demonstration.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_trigger as trigger
from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_nor as nor
from research.general.complexity.three import PRELOAD, Segments
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary

tally = nor.tally
fields = nor.command.fields
# A low pin contributes 31 Q periods and a high pin 36. Both finish in state 2.
ADD = tuple(fields("0"+p+"041011132101110022212") for p in ("01", "2"))
# The low register gains 41 pulses, the high register 46. TURN adds 14 to each.
BALANCE = fields("00310000003100132100411040010212") + nor.command.TURN


def scaled(program):
    """Give every possible nonzero result at least five pulses."""
    return tally.Program(tuple((x, 5*k, y) for x, k, y in program.terms))


@lru_cache(maxsize=4)
def plate(j, backend="auto"):
    """Return the constant part from the first reset through the Q shield."""
    if j < 1:
        raise ValueError("invalid age")
    if not PRELOAD.is_file():
        raise FileNotFoundError("run make preload_fast")
    builder = Segments()
    builder.parts.append(("", trigger.HISTORY*j))
    for _ in range(3):
        trigger.append_fields(builder, "00001010210", 11)
        builder.append(trigger.RAW, 114, trigger.PRELUDE[::-1])
        trigger.append_fields(builder, "022102", 9)
    trigger.append_fields(builder, "010000", 5)
    builder.parts.append((f"{0x3e28:014b}"*(12*(84+j)), ""))
    raw = builder.build(backend)
    if len(raw) != 1458+168*(84+j):
        raise AssertionError("unexpected shield size")
    # The physical input is two steps after the unshifted layout. The
    # chronological input trits at the plate boundary are 2 then 0.
    v = int(raw, 2)
    for mask in (3, 0):
        v ^= (v << 1) | (v << 2) | mask
    return f"{v % (1 << len(raw)):0{len(raw)}b}"[::-1]


@dataclass(frozen=True)
class Board:
    row: Row
    start: int
    counter: int
    age: int

    @property
    def wall(self):
        return self.counter+1458+168*(84+self.age)+994

    @property
    def origin(self):
        return 120*(84+self.age)+718

    def contact(self, j):
        if j < 0:
            raise ValueError("negative visit")
        return self.origin+768*j, self.origin-self.wall-324*j

    def pin(self, j):
        if j < 0:
            raise ValueError("negative data index")
        return -(self.wall+1092*j+521)

    def literal(self, j):
        if not 0 <= j < (self.counter-self.start)//578:
            raise ValueError("invalid count input")
        return -(self.start+578*j+21)


def install(program, values, bits, pins, backend="auto"):
    """Prepare the row without evaluating a formula, popcount or NOR."""
    binary(bits)
    binary(pins)
    *ops, terminal = scaled(program).opcodes(values)
    if terminal != "?" or len(BALANCE) != 994 or any(len(w) != 578 for w in ADD):
        raise ValueError("unexpected phase convention")
    fee = sum(tally.weight.TABLE[o][1] for o in ops)
    age = 1+fee+31*len(bits)
    header = tally.weight.finger.START + "".join(map(tally.weight.block, ops))
    prefix = header + "".join(ADD[int(d)] for d in bits)
    tape = prefix + plate(age, backend) + BALANCE + "".join(nor.RECORDS[int(d)] for d in pins)
    return Board(Row(tape[::-1], 1-len(tape), left=nor.RECORDS[0]),
                 len(header), len(prefix), age)


def observe(board, count, backend="auto", at=None):
    """Sample once, using a fixed schedule. All observations are passive."""
    if count < 1 or (at is not None and not 0 <= at < count):
        raise ValueError("invalid length or intervention index")
    marks = []

    def diagonal(t, r, length):
        for i in range(length):
            marks.append((t+i, t+i-r+1, 2))

    diagonal(12*board.age-2, board.counter, 6)
    for r, t in ((board.counter+1458, 12*(84+board.age)-2),
                 (board.wall-994, board.origin-720)):
        diagonal(t, r, 72)
    for j in range(count):
        t, z = board.contact(j)
        marks.append((t+9, z-1, 1))
        diagonal(t+468, t-z+670, 12)
    t, z = board.contact(count)
    marks.append((t+9, z-1, 1))
    flip = None
    if at is not None:
        t, z = board.contact(at)
        flip = t+9, z-1
    engine, data = sample(board.row, marks, backend, flip=flip)
    data = iter(data)

    def trace(length):
        return "".join("2" if x == "1" else y for x, y in (next(data) for _ in range(length)))

    arriving = trace(6)
    if arriving not in (nor.prime.PATTERNS[2][:6], nor.prime.Q[:6]):
        raise AssertionError(("incoming", arriving))
    flag = int(arriving != nor.prime.Q[:6])
    target = nor.prime.Q*(0 if flag else 5) + trigger.REGISTER[flag]
    for name in ("clamp", "shield"):
        if not trace(72).startswith(target):
            raise AssertionError(("register", name, flag))
    visits = []
    b = flag
    for j in range(count):
        raw = int(next(data))
        if raw != b:
            raise AssertionError(("handoff", j, b, raw))
        if at == j:
            b = 1-b
        d = board.row[board.pin(j)]
        pulse = trace(12)
        y = int(pulse[3] == "2")
        if y != 1-int(b or d) or y != int(pulse == nor.prime.Q):
            raise AssertionError(("NOR", j, b, d, y))
        visits.append((b, d, y))
        b = y
    if b != int(next(data)):
        raise AssertionError("last handoff")
    return engine, flag, visits


def replay(program, values, bits, pins, *, count=6, backend="auto", at=None):
    board = install(program, values, bits, pins, backend)
    natural = observe(board, count, backend)
    _, score, _ = tally.weight.execute(program.opcodes(values))
    if natural[1] != int(score+bits.count("1") == 0):
        raise AssertionError("zero test")
    edited = None
    if at is not None:
        edited = observe(board, count, backend, at)
        if edited[1] != natural[1] or edited[2][:at] != natural[2][:at]:
            raise AssertionError("the intervention changed an earlier result")
        different = True
        for old, new in zip(natural[2][at:], edited[2][at:], strict=True):
            different = different and not old[1]
            if (old[2] != new[2]) != different:
                raise AssertionError(("sensitivity", old, new))
    return natural, edited


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--term", action="append", nargs=2, metavar=("FORMULA", "WEIGHT"))
    parser.add_argument("--bit", action="append", nargs=2, metavar=("NAME", "VALUE"))
    parser.add_argument("--count-inputs", type=binary, default="001")
    parser.add_argument("--pins", type=binary, default="00101")
    parser.add_argument("--count", type=int, default=6)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--flip", type=int, help="also reverse the control at this visit")
    args = parser.parse_args()
    if not EXE.is_file() or not PRELOAD.is_file():
        raise SystemExit("Run make orbit_fast preload_fast")
    program = tally.compile_terms((s, int(w)) for s, w in args.term or ())
    values = {x: int(v) for x, v in args.bit or ()}
    board = install(program, values, args.count_inputs, args.pins, args.backend)
    natural, edited = replay(program, values, args.count_inputs, args.pins,
                             count=args.count, backend=args.backend, at=args.flip)
    print(natural[0], "cells", len(board.row.data), "first gate", board.contact(0))
    print("zero", natural[1], "NOR (control,data,result)", natural[2])
    if edited is not None:
        print("diagnostic", args.flip, edited[2])


if __name__ == "__main__":
    main()
