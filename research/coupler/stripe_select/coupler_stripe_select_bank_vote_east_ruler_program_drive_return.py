"""Native replays for the staggered, addressed moving bank."""

from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import EXE, suffix
from research.general.rule30.rule30 import Row
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_program_drive import drive


# East first. Index by (d,z,u) as a three-bit binary number.
TILES = {
    "keep": (
        "011001011010011100000000111000",
        "011001011010011100111000000000",
        "010011000101001001000111000010",
        "010011000101001001110100010000",
        "010011100100111010011101101000",
        "010011001010001110111010000010",
        "001101011100100111011001000010",
        "001000110000001011100001110010",
    ),
    "low": (
        "011101000100011000001010000010",
        "011101000100011000100100010000",
        "011000000001000001001101010010",
        "011101000110100001101000000010",
        "011010100010011010010010010010",
        "011010100010011010111010000010",
        "011001011001010011010010000000",
        "011001011001010011101100101101",
    ),
    "high": (
        "011101001110011000010111000000",
        "011101001110011000101101010010",
        "010000000010000001001101010000",
        "010000000010000001101010000010",
        "010001001001110010010010000010",
        "010001110010011010111010000000",
        "011000101101000011010111000000",
        "011000101101000011101101010010",
    ),
}


def record(tag, d, z, u, route):
    word = TILES[tag][4*d+2*z+u]
    if route == "hold":
        return word+"0"*36
    head = {"keep": 0xA00, "low": 2, "high": 0}[tag]
    mid = {"data": 0, "sum": 2, "branch": 0x900}[route]
    return word+f"{head:012b}{2*d:06b}{mid*z:012b}{2*u*(route == 'branch'):06b}"


def board(op, c, orders):
    data = f"{drive(op, 0, 0, c):017b}0010000010"+"".join(record(*r) for r in orders)
    return Row(data[::-1], start=17-len(data))


def expected(op, c, orders):
    a = c ^ (1-op)
    for tag, d, z, u, route in orders:
        bit = d ^ int(tag == ("high" if a else "low"))
        total, branch = z ^ bit, u ^ (z | bit)
        yield f"{u}{z}{bit}0", f"{branch}{total}"
        a = {"hold": a, "data": bit, "sum": total, "branch": branch}[route]


def check_first(backend="auto"):
    """Directly replay all 96 suffixes up to tick 2^22 from their literal input."""
    if backend == "auto" and not EXE.is_file():
        raise RuntimeError("build orbit_fast for the long replay")
    dyadic = set(range(8, 23))
    count = 0
    windows = [(38, 37, 3), (39, 38, 1)]
    for k in range(8, 23):
        t = (1 << k)-6
        windows.extend(((t, t-29, 4), (t+1, t-28, 2), (t+6, t-23, 46)))
    for op, c, tag, d, z, u in product(range(2), range(2), TILES, *[range(2)]*3):
        orders = [(tag, d, z, u, "hold")]
        row = board(op, c, orders)
        before, after = next(expected(op, c, orders))
        engine, frames = suffix(row, windows, backend)
        if frames[:2] != [f"0{c ^ (1-op)}0", str(c ^ (1-op))]:
            raise AssertionError("literal launch")
        for i in range(15):
            if frames[2+3*i:4+3*i] != [before, after]:
                dyadic.discard(8+i)
        if frames[-1] != row.data[-46:]:
            raise AssertionError("shorter common return failed")
        count += 1
    if dyadic != {22}:
        raise AssertionError(f"unexpected common display powers {dyadic}")
    return engine, count, min(dyadic)


def predecessor(data):
    """Compute the unique predecessor in the moving suffix with zero east."""
    a = b = 0
    prev = []
    for bit in reversed(data):
        v = int(bit) ^ (a | b)
        prev.append(str(v))
        a, b = v, a
    return "".join(reversed(prev))


def check_many(backend="auto"):
    """Replay only the six physical ticks preceding a full return of 96 records."""
    records = list(product(TILES, range(2), range(2), range(2),
                           ("hold", "data", "sum", "branch")))
    for op, c in product(range(2), repeat=2):
        row = board(op, c, records)
        data = row.data
        for _ in range(6):
            data = predecessor(data)
        windows = [(t, t+row.start, len(data)) for t in (0, 1, 6)]
        engine, (first, second, last) = suffix(Row(data, start=row.start), windows, backend)
        if last != row.data:
            raise AssertionError("return")
        for i, (before, after) in enumerate(expected(op, c, records)):
            j = -29-66*i-row.start
            if first[j:j+4] != before or second[j:j+2] != after:
                raise AssertionError(("addressed operation", i))
    return engine, len(records)


LITERAL = {
    "or": ("00100011101101000", "000110010000000010011101000111"),
    "orNot": ("00110010010001101", "000110010000000010011101000111"),
    "xor": ("00111000001100101", "001001110100000100011001000000"),
    "xorNot": ("01100001001100101", "001001110100000100011001000000"),
}


def check_single(backend="auto"):
    """Replay six return ticks with a solitary edit and an arbitrarily spaced target."""
    count = 0
    for op, c, gate, n in product(range(2), range(2), LITERAL, (0, 1, 8, 31)):
        rows = []
        head, tail = LITERAL[gate]
        orders = [("keep", i % 2, 0, 1, "hold") for i in range(n)]
        orders.append(("high", 0, 0, 0, "hold"))
        payload = "".join(record(*r) for r in orders)
        for z in range(2):
            bits = f"{drive(op, 0, 0, c):017b}0010000010"+head+str(z)+tail+payload
            data = bits[::-1]
            rows.append(data)
            start = 17-len(data)
            for _ in range(6):
                data = predecessor(data)
            windows = [(t, t+start, len(data)) for t in (0, 1, 6)]
            engine, (before, after, last) = suffix(Row(data, start=start), windows, backend)
            a = c ^ (1-op) ^ int(gate.endswith("Not"))
            j = -29-start
            if before[j:j+4] != f"0{z}{a}0" or after[j:j+2] != f"{a | z}{a ^ z}":
                raise AssertionError("literal input or operator")
            b = int(after[j + int(gate.startswith("xor"))])
            for k in range(n+1):
                i = j-48-66*k
                want = f"10{k % 2}0" if k < n else f"00{b}0"
                if before[i:i+4] != want:
                    raise AssertionError("addressed readout")
            if last != rows[-1]:
                raise AssertionError("literal return")
            count += 1
        if [i+start for i, (a, b) in enumerate(zip(*rows)) if a != b] != [-28]:
            raise AssertionError("more than one pin")
    return engine, count


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print("Direct first-slot checks and common power", *check_first(args.backend))
    print("Six-tick replay, slots per row", *check_many(args.backend))
    print("Single-pin six-tick replays", *check_single(args.backend))
