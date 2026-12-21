"""Replay a chain in which each NOR result controls the next operation."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_command as command
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary

tally = command.tally
prime = command.prime
FINISH = command.fields("2010020002110212")
RECORDS = tuple(command.RELAY + command.TURN + command.fields("2"+pin+"01212112") + FINISH
                for pin in ("01", "2"))


@dataclass(frozen=True)
class Board:
    row: Row
    wall: int
    base: int
    capacity: int

    def pin(self, j):
        if j < 0:
            raise ValueError("negative data index")
        return -(self.wall + 1092*(self.base//27+j) + 521)

    def station(self, j):
        if j < 0:
            raise ValueError("negative station index")
        return -self.wall-216-324*j

    def contact(self, score, j=0):
        if not 0 <= score <= self.capacity or j < 0:
            raise ValueError("invalid candidate score or visit")
        q, r = divmod(self.base+score, 27)
        return 1092*q+12*r-2+768*j, 12*r-self.wall-2-324*j


def install(program, values, pins):
    """Copy constants and input literals. The launch row never uses the score."""
    binary(pins)
    *ops, terminal = program.opcodes(values)
    if terminal != "?" or any(len(record) != 1092 for record in RECORDS):
        raise ValueError("unexpected tally or phase convention")
    fee = sum(tally.weight.TABLE[op][1] for op in ops)
    pad = 23*(29+fee) % 54
    base = 29+fee+7*pad
    prefix = (tally.weight.finger.START + "".join(map(tally.weight.block, ops)) +
              command.LINK*pad + command.TURN*2)
    tape = prefix + RECORDS[0]*(base//27) + "".join(RECORDS[int(d)] for d in pins)
    return Board(Row(tape[::-1], 1-len(tape), left=RECORDS[0]),
                 len(prefix), base, program.capacity)


def reports(board, count, backend="auto"):
    """First local packets at the fixed NOR stations, starting at tick zero.

    The score must be divisible by 27. The scan bound uses only the program
    capacity. The common packet contains the complemented incoming control.
    """
    if count < 1:
        raise ValueError("need a positive station count")
    sites = [board.station(j) for j in range(count)]
    through = board.contact(board.capacity, count-1)[0]+455
    engine, data = command.reports(board.row, sites, through, backend)
    if any(entry is None for entry in data):
        raise AssertionError("missing first response")
    return engine, [(t, 1-b, y, label) for t, b, y, label in data]


def _observe(board, count, backend, forced=None):
    windows = {}

    def watch(key, t, x, length=1):
        for i in range(length):
            windows[key, i] = t+i, x+i, 2

    for s in range(board.capacity+1):
        t, z = board.contact(s)
        watch(("arrival", s), t, z+1, 6)
        for j in range(count):
            t, z = board.contact(s, j)
            watch(("key", s, j), t+9, z-1)
            watch(("relay", s, j), t+168, z-71, 12)
            watch(("invert", s, j), t+336, z-143, 12)
            watch(("pulse", s, j), t+468, z-201, 12)
            watch(("label", s, j), t+528, z-215, 12)
            watch(("return", s, j), t+768, z-323, 19)
            watch(("next", s, j), t+777, z-325)
    order = sorted(windows, key=lambda key: windows[key][0])
    flip = None if forced is None else forced[1]
    engine, data = sample(board.row, [windows[key] for key in order], backend, flip=flip)
    got = dict(zip(order, data, strict=True))

    def trace(key, length=12):
        return "".join("2" if u[0] == "1" else u[1]
                       for u in (got[key, i] for i in range(length)))

    for s in range(board.capacity+1):
        if trace(("arrival", s), 6) != prime.Q[:6]:
            break
    else:
        raise AssertionError("no marker in the scheduled windows")
    q = s//27
    b = 0
    for i in range(q):
        b = 1-int(b or board.row[board.pin(i)])
    if trace(("arrival", s), 6) != prime.PATTERNS[2+b][:6]:
        raise AssertionError(("arrival", s, b))
    visits = []
    for j in range(count):
        d = board.row[board.pin(q+j)]
        raw = int(got[("key", s, j), 0][0])
        if raw != b:
            raise AssertionError(("key", j, b, raw))
        # orbit_fast reports the state just before a requested diagnostic flip.
        if forced is not None and forced[0] == j:
            b = 1-b
        if not trace(("relay", s, j)).startswith(prime.PATTERNS[2+b]):
            raise AssertionError(("relay", j, b))
        if not trace(("invert", s, j)).startswith(prime.PATTERNS[3-b]):
            raise AssertionError(("invert", j, b))
        y = int(got[("pulse", s, j), 3][0])
        if y != 1-int(b or d) or (trace(("pulse", s, j)) == prime.Q) != y:
            raise AssertionError(("NOR", j, b, d, y))
        label = 2+(1-b)*(1+d)
        if not trace(("label", s, j)).startswith(prime.PATTERNS[label]):
            raise AssertionError(("label", j, label))
        marker = prime.PATTERNS[3] if y else "2120122121212121212"
        if not trace(("return", s, j), 19).startswith(marker):
            raise AssertionError(("return", j, y))
        next_cell = int(got[("next", s, j), 0][0])
        if next_cell != y:
            raise AssertionError(("handoff", j, y, next_cell))
        visits.append((b, d, y, label))
        b = next_cell
    return engine, s, visits


def replay(program, values, pins, *, count=5, at=None, backend="auto"):
    """Run one natural trajectory, optionally comparing a single intervention."""
    if count < 1 or (at is not None and not 0 <= at < count):
        raise ValueError("invalid number of visits or intervention index")
    board = install(program, values, pins)
    natural = _observe(board, count, backend)
    _, reference, _ = tally.weight.execute(program.opcodes(values))
    if natural[1] != reference:
        raise AssertionError((natural[1], reference))
    edited = None
    if at is not None:
        t, z = board.contact(natural[1], at)
        edited = _observe(board, count, backend, (at, (t+9, z-1)))
        if edited[1] != natural[1] or edited[2][:at] != natural[2][:at]:
            raise AssertionError("the intervention changed an earlier gate")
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
    parser.add_argument("--pins", type=binary, default="00101")
    parser.add_argument("--count", type=int, help="visits (default 1 with --listen, else 6)")
    parser.add_argument("--backend", default="auto")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--flip", type=int, help="also reverse the control at this visit")
    mode.add_argument("--listen", action="store_true",
                      help="scan fixed patches from tick zero (weights divisible by 27)")
    args = parser.parse_args()
    if not EXE.is_file() and args.term and args.backend != "python":
        raise SystemExit("Run make orbit_fast for a weighted replay")
    program = tally.compile_terms((s, int(w)) for s, w in args.term or ())
    values = {x: int(b) for x, b in args.bit or ()}
    board = install(program, values, args.pins)
    if args.count is None:
        args.count = 1 if args.listen else 6
    if args.count <= 0:
        parser.error("--count must be positive")
    if args.listen:
        if any(n % 27 for _, n, _ in program.terms):
            parser.error("--listen requires weights divisible by 27")
        engine, data = reports(board, args.count, args.backend)
        print(engine, "site, first tick, incoming control, NOR, label")
        for j, entry in enumerate(data):
            print(board.station(j), *entry)
        return
    results = replay(program, values, args.pins, count=args.count,
                     at=args.flip, backend=args.backend)
    for kind, result in zip(("natural", "intervention"), results, strict=True):
        if result is None:
            continue
        engine, score, visits = result
        print(kind, engine, "score", score, "address", score//27)
        print("output tick/site, next control tick/site, control, data, NOR, label")
        for j, visit in enumerate(visits):
            t, z = board.contact(score, j)
            print(t+471, z-198, t+777, z-325, *visit)


if __name__ == "__main__":
    main()
