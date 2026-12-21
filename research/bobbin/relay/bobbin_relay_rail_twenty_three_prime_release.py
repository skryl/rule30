"""Hand a formula result from a generated count to a two-literal command.

A weighted score determines how many complete 48-tick periods elapse.
The extra formula supplies one optional 12-tick pulse. Either value
produces the same strobe tick. An external reader looks for that strobe
on an assignment-independent grid. The orbit is never edited except in
the separate optional intervention.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_command as command
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary

tally = command.tally
PANEL = int("7a1603173c90e028acb811a5044a94edf083210a4431c50d72ca34923c56a65a45ca6468c7d0"
            "133ba9d4563c4193327f9ace56c13418a8c2ea3e28f8ba8f8bc62ea3e2f18ba8", 16)


def _plate():
    """The 559-ray crossing and first following ray in the shifted phase."""
    x = PANEL
    for drive in (3, 0):
        x ^= (x << 1) | (x << 2) | drive
    return f"{x % (1 << 560):0560b}"[::-1]


PLATE = _plate()
_STOCK = int("372c653cb03bc64951f3170ac41422fcf96473904e52b929ac84c87965867639f8a5e19a97a803b3"
             "4dbe7f5d8d9fc16beed5ae513e037bd6f03abd74beb7eb669cb532e688762d91d8ab6d1fa54f67cc87e3", 16)
STOCK = f"{_STOCK:0656b}"[::-1]


@dataclass(frozen=True)
class Board:
    row: Row
    wall: int
    base: int
    capacity: int

    @property
    def selector(self):
        return -self.wall-560

    @property
    def target(self):
        return -self.wall-561

    def contact(self, j):
        if not 0 <= j <= self.capacity:
            raise ValueError("invalid score candidate")
        t = 423+48*(self.base//4+j)
        return t, t-self.wall-557

    def visit(self, j, k):
        if k < 1:
            raise ValueError("the first recurrent marker has index one")
        t, z = self.contact(j)
        return t+27*k, z-1-14*k


def combine(program, operand):
    """Give the extra formula weight one and every score term four times its weight."""
    first = tally.compile_terms(((operand, 1),))
    return tally.Program(first.terms + tuple((p, 4*w, s) for p, w, s in program.terms))


def install(program, operand, values, pins, *, periodic=False):
    """Assign only constants and literal inputs, without evaluating formulas."""
    if len(binary(pins)) != 2:
        raise ValueError("require one selector and one target")
    *ops, terminal = combine(program, operand).opcodes(values)
    if terminal != "?":
        raise ValueError("unexpected tally")
    fee = sum(tally.weight.TABLE[op][1] for op in ops)
    pad = (29+fee) % 8
    base = 29+fee+7*pad
    header = tally.weight.finger.START+"".join(map(tally.weight.block, ops))
    prefix = header + command.LINK*pad + command.TURN*2
    if periodic:
        if pins != "10":
            raise ValueError("the periodic continuation fixes the two pins to 10")
        tape = prefix + PLATE[:559]
        row = Row(tape[::-1], 1-len(tape), left=STOCK)
        return Board(row, len(prefix), base, program.capacity)
    tape = prefix + PLATE + pins
    return Board(Row(tape[::-1], 1-len(tape)), len(prefix), base, program.capacity)


def _read(board, backend, relay=0, flip=None):
    """Read the unedited strobe and both updates from one trajectory."""
    points = []
    for j in range(board.capacity+1):
        t, z = board.contact(j)
        points.extend([(t, z-4, 5), (t+1, z-1, 2), (t+2, z-2, 1), (t+3, z-1, 1)])
    for j in range(board.capacity+1):
        for k in range(1, relay+1):
            t, z = board.visit(j, k)
            points.extend((t+l, z+l, 2) for l in range(4))
    order = sorted(range(len(points)), key=lambda i: points[i][0])
    engine, samples = sample(board.row, (points[i] for i in order), backend, flip=flip)
    data = [None]*len(points)
    for i, bits in zip(order, samples, strict=True):
        data[i] = bits
    d = int(board.row[board.selector])
    f = int(board.row[board.target])
    for j in range(board.capacity+1):
        raw, passed, first, second = data[4*j:4*j+4]
        if raw[3] == "1":
            continue
        b = int(raw[4])
        saved = f ^ ((1-d) & (j % 2))
        if raw != f"{saved}{1-d}00{b}" or passed != f"{b}1":
            raise AssertionError(("strobe or handoff", j, raw, passed))
        # orbit_fast samples the diagnostic tick before performing the edit.
        used = b ^ (flip is not None)
        expected = (f ^ (used if d else j % 2), 1 ^ saved ^ used)
        if (int(first), int(second)) != expected:
            raise AssertionError(("updates", j, first, second, expected))
        start = 4*(board.capacity+1+j*relay)
        for k in range(relay):
            cells = data[start+4*k:start+4*k+4]
            marker = "".join("2" if x[0] == "1" else x[1] for x in cells)
            if marker != ("1212" if used else "2121"):
                raise AssertionError(("recurrent marker", j, k+1, marker, used))
        return engine, j, b, *expected
    raise AssertionError("missing release")


def replay(program, operand, values, pins, *, relay=0, intervention=False, backend="auto"):
    if relay < 0:
        raise ValueError("negative relay count")
    board = install(program, operand, values, pins, periodic=relay > 0)
    natural = _read(board, backend, relay)
    _, full, _ = tally.weight.execute(combine(program, operand).opcodes(values))
    if 4*natural[1]+natural[2] != full:
        raise AssertionError(("score", natural, full))
    edited = None
    if intervention:
        t, z = board.contact(natural[1])
        edited = _read(board, backend, relay, (t+1, z-1))
        if edited[1:3] != natural[1:3] or (edited[3] != natural[3]) != (pins[0] == "1"):
            raise AssertionError(("intervention", natural, edited))
        if edited[4] == natural[4]:
            raise AssertionError("the second update did not change")
    return board, natural, edited


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--term", action="append", nargs=2, metavar=("FORMULA", "WEIGHT"))
    parser.add_argument("--operand", default="~x")
    parser.add_argument("--bit", action="append", nargs=2, metavar=("NAME", "VALUE"))
    parser.add_argument("--pins", type=binary, default="10", help="selector, then target")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--intervention", action="store_true")
    parser.add_argument("--relay", type=int, default=0,
                        help="continue on periodic stock and check this many markers (pins 10)")
    args = parser.parse_args()
    if not EXE.is_file() and args.backend != "python":
        raise SystemExit("run make orbit_fast for the weighted replay")
    program = tally.compile_terms((s, int(w)) for s, w in args.term or ())
    values = {x: int(b) for x, b in args.bit or (("x", 0),)}
    board, natural, edited = replay(program, args.operand, values, args.pins,
                                   relay=args.relay, intervention=args.intervention, backend=args.backend)
    engine, score, b, first, second = natural
    t, z = board.contact(score)
    print(engine, "patch", len(board.row.data), "score", score, "operand", b)
    print("selector", board.selector, "target", board.target, "initial bits", args.pins)
    print("strobe", t, z-1, "handoff", t+1, z-1)
    print("first", t+2, z-2, first, "second", t+3, z-1, second)
    if args.relay:
        print("relay markers", args.relay, "last tick and site", *board.visit(score, args.relay))
    if edited is not None:
        print("single handoff flip, first", edited[3], "second", edited[4])


if __name__ == "__main__":
    main()
