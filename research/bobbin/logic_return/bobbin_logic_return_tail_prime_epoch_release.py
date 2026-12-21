"""A weighted release into two address bits and a literal target.

The full replay builds one row between zero exteriors and inspects
each candidate arrival time on that same trajectory. The formulas
are evaluated separately only as a check after the physical run.
"""
from argparse import ArgumentParser
from itertools import product

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_release as release
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row

tally = release.tally


def install(program, operand, values, suffix, *, width=8):
    """Install an unrestricted bit string, lowest ray first, after the cut."""
    if suffix < 0:
        raise ValueError("expected a nonnegative suffix")
    *ops, terminal = release.combine(program, operand).opcodes(values)
    if terminal != "?":
        raise ValueError("unexpected tally")
    fee = sum(tally.weight.TABLE[op][1] for op in ops)
    pad = (9*(29+fee)) % 16
    base = 29+fee+7*pad
    header = tally.weight.finger.START+"".join(map(tally.weight.block, ops))
    prefix = header+release.command.LINK*pad+release.command.TURN*2
    tape = prefix+release.PLATE[:559]+f"{suffix:0{width}b}"[::-1]
    return release.Board(Row(tape[::-1], 1-len(tape)), len(prefix), base, program.capacity)


def observe(board, width, backend="auto"):
    """Read the two marker wires and two entire suffix snapshots."""
    if backend == "python" or not EXE.is_file():
        raise ValueError("build orbit_fast for the long replay")
    points = []
    for j in range(board.capacity+1):
        t, z = board.contact(j)
        points.extend([(t, z-1, 2), (t+8, z+7-width, width), (t+9, z+8-width, width)])
    engine, observations = sample(board.row, points, backend)
    for j in range(board.capacity+1):
        marker, first, second = observations[3*j:3*j+3]
        if marker[0] == "0":
            return engine, j, int(marker[1]), int(first, 2), int(second, 2)
    raise AssertionError("missing release")


def replay(program, operand, values, d, y, *, more=0, backend="auto"):
    if d not in range(4) or y not in range(2) or more < 0:
        raise ValueError("expected address 0 to 3, target bit and nonnegative suffix")
    board = install(program, operand, values, 19 | d << 5 | y << 7 | more << 8)
    engine, j, b, first, second = observe(board, 8, backend)
    _, full, _ = tally.weight.execute(release.combine(program, operand).opcodes(values))
    if 4*j+b != full:
        raise AssertionError(("score", j, b, full))
    z = (j-d-2*b) % 4
    written = y ^ (d & 1) ^ (d == (j+1-2*b) % 4)
    if first != 18-2*b+32*z+128*written or second >> 7 != written ^ (z != 0):
        raise AssertionError(("address", j, b, d, y, first, second))
    return engine, j, b, first, second

# Consecutive low-to-high rays use powers of two. These locations
# can also be certified by the first differing bit on the raw runs.
RAYS = (5, 6, 9, 10, 12, 14, 16, 18, 21, 22, 24)


def receiver(k, u, d, y):
    """Load a single formula x with weight 2**k, and literal D,Y."""
    if k not in range(len(RAYS)) or any(b not in range(2) for b in (u, d, y)):
        raise ValueError("expected listed digit and three bits")
    n = RAYS[k]
    program = tally.compile_terms([("x", 1 << k)])
    return install(program, "0", {"x": u}, 19 | d << (n+1) | y << (n+2), width=n+3)


def visits(k, u, d, y, backend="auto"):
    """Sample both candidate dates in a single accelerated replay."""
    if backend == "python" or not EXE.is_file():
        raise ValueError("build orbit_fast for the long replay")
    board = receiver(k, u, d, y)
    n = RAYS[k]
    span = n//2+2
    points = []
    for a in range(2):
        t, z = board.contact(a << k)
        points.append((t, z-1, 2))
        points.extend((t+8+j, z+4+j-n, n+3) for j in range(span))
    engine, raw = sample(board.row, points, backend)
    for a in range(2):
        i = a*(span+1)
        if raw[i][0] == "1":
            continue
        if a != u or raw[i] != "00":
            raise AssertionError(("release", k, u, d, y, a, raw[i]))
        return engine, tuple(int(b, 2) for b in raw[i+1:i+1+span])
    raise AssertionError("absent marker")


def orientation(table):
    """Recover signs from the four target values, or return None for even parity."""
    if table[0] ^ table[1] ^ table[2] ^ table[3]:
        a = table[0] ^ table[1]
        p = table[0] ^ table[2]
        c = table[0] ^ (a & p)
        return a, p, c
    return None


def verify(k, backend="auto"):
    """Compare all three-bit assignments, with no interventions."""
    n = RAYS[k]
    rows = {}
    for inp in product(range(2), repeat=3):
        engine, rows[inp] = visits(k, *inp, backend=backend)
    parity = None
    outputs = []
    for j in range(n//2+1):
        base = rows[0, 0, 0][j]
        for (u, d, y), data in rows.items():
            now = data[j]
            if (now ^ base) & ((2 << n)-1) != u << n:
                raise AssertionError(("first difference", k, j, u, d, y))
            if (now ^ rows[u, 0, 0][j]) >> (n+1) & 1 != d:
                raise AssertionError(("wire", k, j, u, d, y))
            if (now ^ rows[u, d, 0][j]) >> (n+2) != y:
                raise AssertionError(("target", k, j, u, d, y))
            if (now ^ data[j+1]) >> (n+2) != bool((now >> n) & 3):
                raise AssertionError(("neighbor use", k, j, u, d, y))
        table = [rows[u, d, 0][j+1] >> (n+2) for u, d in product(range(2), repeat=2)]
        signs = orientation(table)
        if parity is None:
            parity = int(signs is None)
        if (j % 2 == parity) != (signs is not None):
            raise AssertionError(("alternation", k, j, table))
        if signs is not None:
            a, p, c = signs
            for (u, d, y), data in rows.items():
                if data[j+1] >> (n+2) != y ^ c ^ ((u ^ a) & (d ^ p)):
                    raise AssertionError(("target write", k, j, u, d, y, signs))
            outputs.append((j+1, signs))
    return engine, n, outputs


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--digit", type=int, help="check all eight loaded triples for one digit")
    parser.add_argument("--all", action="store_true", help="check all 64 low-address inputs")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.digit is not None:
        engine, n, writes = verify(args.digit, args.backend)
        print(engine, "digit", args.digit, "at", n, "output delays and signs", writes)
    if args.all or args.digit is None:
        program = tally.compile_terms([("x", 1), ("v", 2)])
        count = 0
        for d, y, a, b in product(range(4), range(2), range(4), range(2)):
            values = {"x": a % 2, "v": a//2, "z": b}
            engine, j, r, first, second = replay(program, "z", values, d, y,
                                                 more=457+count, backend=args.backend)
            if j != a or r != b:
                raise AssertionError(("inputs", j, r, a, b))
            count += 1
        print(engine, count, "low-address assignments")


if __name__ == "__main__":
    main()
