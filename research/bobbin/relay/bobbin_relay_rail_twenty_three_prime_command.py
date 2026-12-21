"""Replay the score-controlled command on an unedited orbit and test one intervention.

The initializer does not know the score. With weights divisible by 18, a
fixed spatial patch reports the first result. The general replay uses
externally scheduled probes. Neither reader is an all-time halt detector.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_prime as prime
from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_tally as tally
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary


def fields(tiles):
    return "".join(tally.weight.finger.PHASE[int(c)] for c in tiles)


LINK = fields("0001011")
TURN = fields("00020020212")
RELAY = fields("01000002312")
PLATES = tuple(RELAY + fields("2" + pin + "01212112") + TURN for pin in ("01", "2"))


@dataclass(frozen=True)
class Board:
    row: Row
    wall: int
    base: int
    capacity: int
    pins: str

    def pin(self, j):
        """One uncomplemented literal per inhibit bit, with zeros after the program."""
        if j < 0:
            raise ValueError("negative command index")
        return -(self.wall + 744*(self.base//18 + j) + 281)

    @property
    def receiver(self):
        return -self.wall - 144

    def station(self, j):
        if j < 0:
            raise ValueError("negative station index")
        return self.receiver - 216*j

    def contact(self, score, j=0):
        """Start tick and physical origin of visit j after a possible arrival."""
        if not 0 <= score <= self.capacity or j < 0:
            raise ValueError("invalid candidate score or visit")
        q, r = divmod(self.base + score, 18)
        return 744*q + 12*r - 2 + 528*j, 12*r - self.wall - 2 - 216*j


def install(program, values, pins):
    """Assign literals and constant fields without evaluating any formula."""
    binary(pins)
    *ops, terminal = program.opcodes(values)
    if terminal != "?" or len(TURN) != 240 or any(len(p) != 744 for p in PLATES):
        raise ValueError("unexpected tally or phase convention")
    fee = sum(tally.weight.TABLE[op][1] for op in ops)
    pad = 5 * (29 + fee) % 36
    base = 29 + fee + 7*pad
    prefix = tally.weight.finger.START + "".join(map(tally.weight.block, ops)) + LINK*pad + TURN*2
    tape = prefix + PLATES[0]*(base//18) + "".join(PLATES[int(b)] for b in pins)
    row = Row(tape[::-1], 1-len(tape), left=PLATES[0])
    return Board(row, len(prefix), base, program.capacity, pins)


def _listen(data, through):
    """Decode a fixed patch without knowing a candidate arrival schedule."""
    packets = (("0"+prime.Q+"21", 2),
               ("0"+prime.Q+prime.Q+"21", 3),
               ("0"+prime.Q+"2001", 4))

    def fits(t, packet):
        for j, digit in enumerate(packet):
            a = data[t+j]
            if ("2" if a[j] == "1" else a[j+1]) != digit:
                return False
        return True

    for t in range(through+1):
        if not data[t].startswith("00"):
            continue
        for packet, label in packets:
            if fits(t, packet):
                control = 1-int(data[t+14][15])
                output = control * int(data[t+16][16])
                if (control, output) != (label != 2, label == 3):
                    raise AssertionError((control, output, label))
                return t, control, output, label
    return None


def reports(row, sites, through, backend="auto"):
    """Read all fixed patches in a single unedited replay from tick zero.

    Each first packet gives its start time, control, output and label.
    The final sample is at through + 26 so even the longest packet can end.
    """
    sites = tuple(sites)
    if through < 0 or not sites:
        raise ValueError("need a nonnegative time limit and at least one station")
    windows = ((t, site, 28) for t in range(through+27) for site in sites)
    engine, data = sample(row, windows, backend)
    results = [_listen(data[j::len(sites)], through) for j in range(len(sites))]
    return engine, results


def first_response(row, site, through, backend="auto"):
    """The first report at one station, without a score or candidate times."""
    engine, (result,) = reports(row, (site,), through, backend)
    return engine, result


def _observe(board, count, backend, flip=None):
    windows = {}

    def watch(key, t, z, length):
        for i in range(length):
            windows[key, i] = (t+i, z+i, 2)

    for s in range(board.capacity+1):
        t, z = board.contact(s)
        watch(("arrival", s), t, z+1, 6)
        for j in range(count):
            t, z = board.contact(s, j)
            watch(("key", s, j), t+9, z-1, 1)
            watch(("relay", s, j), t, z-13, 12)
            watch(("label", s, j), t+168, z-71, 12)
            watch(("pulse", s, j), t+300, z-129, 12)
            watch(("next", s, j), t+360, z-143, 12)
    order = sorted(windows, key=lambda key: windows[key][0])
    engine, data = sample(board.row, [windows[key] for key in order], backend, flip=flip)
    got = dict(zip(order, data, strict=True))

    def trace(key, length=12):
        return "".join("2" if u[0]=="1" else u[1]
                       for u in (got[key, i] for i in range(length)))

    for s in range(board.capacity+1):
        marker = trace(("arrival", s), 6)
        if marker != prime.Q[:6]:
            break
    else:
        raise AssertionError("no marker in the scheduled windows")
    q = s//18
    if marker != prime.PATTERNS[2+q%2][:6]:
        raise AssertionError((s, marker))
    visits = []
    for j in range(count):
        d = board.row[board.pin(q+j)]
        key = int(got[("key", s, j), 0][0])
        b = (q+j)%2 ^ (flip is not None)
        # The runner samples the edited tick just before the diagnostic flip.
        if key != (b ^ (flip is not None and not j)):
            raise AssertionError((j, key, b))
        control = trace(("relay", s, j))
        label = trace(("label", s, j))
        if (control == prime.Q) != b or not label.startswith(prime.PATTERNS[2+b]):
            raise AssertionError((j, control, label, b))
        pulse = trace(("pulse", s, j))
        out = int(got[("pulse", s, j), 3][0])
        nxt = trace(("next", s, j))
        target = 2 + (1+d)*b
        if (pulse == prime.Q) != out or out != (b and not d):
            raise AssertionError((j, b, d, pulse, out))
        if not nxt.startswith(prime.PATTERNS[target]):
            raise AssertionError((j, target, nxt))
        visits.append((b, d, out, target))
    return engine, s, visits


def replay(program, values, pins, *, count=3, intervention=False, backend="auto"):
    """The natural run always comes first. The edited comparison uses its observed contact."""
    if count < 1:
        raise ValueError("request at least one visit")
    board = install(program, values, pins)
    natural = _observe(board, count, backend)
    _, reference, _ = tally.weight.execute(program.opcodes(values))
    if natural[1] != reference:
        raise AssertionError((natural[1], reference))
    edited = None
    if intervention:
        t, z = board.contact(natural[1])
        edited = _observe(board, count, backend, (t+9, z-1))
        if edited[1] != natural[1]:
            raise AssertionError("the intervention changed the earlier arrival")
    return natural, edited


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--term", action="append", nargs=2, metavar=("FORMULA", "WEIGHT"))
    parser.add_argument("--bit", action="append", nargs=2, metavar=("NAME", "VALUE"))
    parser.add_argument("--pins", type=binary, default="001")
    parser.add_argument("--count", type=int, help="visits (default 1 with --listen, else 4)")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--intervention", action="store_true")
    mode.add_argument("--listen", action="store_true",
                      help="scan fixed patches from tick zero (weights divisible by 18)")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if not EXE.is_file() and args.term and args.backend != "python":
        raise SystemExit("Run make orbit_fast for a weighted replay")
    program = tally.compile_terms((s, int(w)) for s, w in args.term or ())
    values = {x: int(b) for x, b in args.bit or ()}
    board = install(program, values, args.pins)
    if args.count is None:
        args.count = 1 if args.listen else 4
    if args.count <= 0:
        parser.error("--count must be positive")
    if args.listen:
        if any(n % 18 for _, n, _ in program.terms):
            parser.error("--listen requires weights divisible by 18")
        limit = board.contact(board.capacity, args.count-1)[0]+287
        sites = [board.station(j) for j in range(args.count)]
        engine, results = reports(board.row, sites, limit, args.backend)
        print(engine, "site, first tick, control, output, label")
        for site, result in zip(sites, results, strict=True):
            if result is None:
                raise AssertionError(("no command found", site))
            print(site, *result)
        return
    results = replay(program, values, args.pins, count=args.count,
                     intervention=args.intervention, backend=args.backend)
    for kind, result in zip(("natural", "intervention"), results, strict=True):
        if result is None:
            continue
        engine, score, visits = result
        print(kind, engine, "score", score, "address", score//18)
        print("tick site control inhibit output label")
        for j, visit in enumerate(visits):
            t, z = board.contact(score, j)
            print(t+303, z-126, *visit)


if __name__ == "__main__":
    main()
