"""Stationary eleven-tick command reader with a fixed twelve-site alarm.

The replay compares the arithmetic transition with one physical orbit.
A finite observation can use a truncated left tape. periodic_row()
constructs the actual spatially periodic exterior of a repeated script.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.general.orbits import orbits
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row

CODES = {
    "hold": 0x2A8, "check": 0x2A9, "set1": 0x2AA, "set0": 0x2AB,
    "load11": 0x554, "load01": 0x555, "load00": 0x556, "load10": 0x557,
}
ALARM = bits(CODES["check"], 12)


def evolve(word, ticks):
    for _ in range(ticks):
        word ^= (word >> 1) | (word >> 2)
    return word


def advance(op, word):
    if word < 0 or op not in CODES:
        raise ValueError("expected an instruction and a natural number")
    return evolve((word << 11) | CODES[op], 11)


def sense(memory):
    return advance("check", (memory % 512) << 1) & 1


def selector_input(address, old, rest=0):
    if address not in (0, 1) or old not in (0, 1) or rest < 0:
        raise ValueError("expected two bits and a natural number")
    return (rest << 13) | (0x7D4 ^ (0x200*address) ^ (0x42*old))


def _trace(code):
    return [evolve(code, t) & 3 for t in range(11)]


def validate():
    """Independently enumerate the guard and the low-bit instruction laws."""
    for op, code in CODES.items():
        guards = _trace(code)
        for w in range(8192):
            x = (w << 11) | code
            for pair in guards:
                assert x & 3 == pair
                x ^= (x >> 1) | (x >> 2)
            if op.startswith("load"):
                assert bits(x, 2) == op[-2:]
            elif op.startswith("set"):
                assert x & 1 == int(op[-1])
            else:
                flag = (not (w & 1)) and sense(w >> 1)
                assert x & 1 == (flag ^ (op == "hold"))


def _prefix(program):
    """Reconstruct the initial left cells from right to left.

    Extension by any later command only changes cells farther left.
    Return nearest cell first.
    """
    if not program or any(op not in CODES for op in program):
        raise ValueError("expected a nonempty instruction sequence")
    cells = []
    for op in reversed(program):
        code = CODES[op]
        for edge in reversed(_trace(code)):
            u, v = edge & 1, edge >> 1
            for j, bit in enumerate(cells):
                u, v = bit ^ (u | v), u
                cells[j] = u
        cells[:0] = [(code >> i) & 1 for i in reversed(range(11))]
    return "".join(map(str, cells))


@lru_cache(maxsize=8)
def _exterior(program, limit):
    length = 11*len(program)
    initial = _prefix(program)
    history = int(initial, 2)
    mask = (1 << (2*length))-1
    seen = {}
    cells = bytearray(initial, "ascii")
    # A return on the stationary left half determines its continuation
    # one cell at a time from the next 2*length cells.
    while history not in seen:
        if len(seen) >= limit:
            raise ValueError("spatial cycle exceeds requested construction bound")
        seen[history] = len(cells)
        lower = (evolve(history << 1, length) ^ (history >> (length-1))) & 1
        cells.append(48+lower)
        history = ((history << 1) | lower) & mask
    start = seen[history]
    return cells[:start].decode(), cells[start:].decode()


def periodic_row(program, word, limit=1000000):
    """Exact two-tail encoding of a nonempty cycle, without a time bound."""
    if word < 0:
        raise ValueError("expected a natural number")
    pre, left = _exterior(tuple(program), limit)
    return Row(pre[::-1] + bits(word, max(1, word.bit_length())), -len(pre), left)


def replay(program, word, rounds, *, backend="auto", periodic=False):
    """Verify the full stationary word and every physical monitor tick."""
    if word < 0 or rounds < 1 or not program:
        raise ValueError("expected instructions, a natural word and a positive count")
    if periodic:
        row = periodic_row(program, word)
    else:
        # Exactly the part of the unbounded tape needed by the light cone.
        stock = _prefix([program[k % len(program)] for k in range(rounds+1)])
        row = Row(stock[::-1] + bits(word, max(1, word.bit_length())), -len(stock))
    expected, fires = {}, []
    for k in range(rounds+1):
        op = program[k % len(program)]
        if op == "check" and not (word & 1):
            fires.append(11*k)
        text = bits(CODES[op], 11) + bits(word, word.bit_length()+8)
        expected[11*k, -11, len(text)] = text
        word = advance(op, word)
    windows = sorted(list(expected) + [(t, -11, 12) for t in range(11*rounds+1)])
    name, values = orbits.sample(row, windows, backend)
    reports = []
    for key, raw in zip(windows, values):
        if key in expected:
            assert raw == expected[key], (key, raw, expected[key])
        elif raw == ALARM:
            reports.append(key[0])
    assert reports == fires, (reports, fires)
    return name, reports


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word", type=lambda s: int(s, 0))
    cli.add_argument("program", nargs="+", choices=tuple(CODES))
    cli.add_argument("--rounds", type=int, default=12, help="number of instructions to check")
    cli.add_argument("--periodic", action="store_true", help="construct the full left period")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    engine, hits = replay(args.program, args.word, args.rounds,
                          backend=args.backend, periodic=args.periodic)
    print(f"{engine}, reports at ticks {hits}")
