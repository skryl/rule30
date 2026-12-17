"""Replay a 52-tick stationary control, two distant reads and exact reports."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.general.orbits import orbits
from research.quick_library.pulse.quick_library_pulse import evolve
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row

PERIOD = 52
CODES = {
    "probe": 0xC6CDADD65DFF4,
    "hold": 0x9E31EA976760E,
    "set0": 0x9E31EA879091C,
    "set1": 0x9E31EA879088C,
}
TAGS = (0x2A1, 0x155)
MARK = bits(CODES["probe"], 52) + bits(TAGS[1], 9)


def load(control, memory):
    if control not in (0, 1) or memory < 0:
        raise ValueError("expected one control bit and a natural memory word")
    return TAGS[control] | (memory << 10)


def register(word):
    if word < 0:
        raise ValueError("negative word")
    if word & 0x3FF == TAGS[0]:
        return 0
    if word & 0x1FF == TAGS[1]:
        return 1
    raise ValueError("invalid register prefix")


def selector(address, left, right, rest=0):
    if rest < 0 or {address, left, right} - {0, 1}:
        raise ValueError("expected three bits and a natural suffix")
    return 0x2A1 | (address << 13) | (left << 14) | (right << 16) | (rest << 23)


def distant(a, d):
    if {a, d} - {0, 1}:
        raise ValueError("expected two bits")
    return 0x2A1 | (a << 554) | (d << 1791)


def advance(op, word):
    if op not in CODES:
        raise ValueError("unknown command")
    register(word)
    return evolve(CODES[op] | (word << 52), 52)


def sense(word):
    return evolve(CODES["probe"] | ((word & 0x7FFFFF) << 52), 12) >> 50 & 1


def response(memory):
    return sense(load(0, memory))


def _pairs(op):
    z = CODES[op] | (TAGS[1] << 52)
    for _ in range(52):
        yield z & 3
        z ^= (z >> 1) | (z >> 2)


def validate():
    """Check prefixes against both possible new upper bits at each tick."""
    for op, b in product(CODES, (0, 1)):
        length = 10 - b
        width = 52 + length + 5
        states = {(CODES[op] | ((TAGS[b] | (i << length)) << 52), 0)
                  for i in range(32)}
        for t, edge in enumerate(_pairs(op)):
            more = set()
            for x, d in states:
                assert x & 3 == edge
                if op == "probe":
                    if t == 12:
                        d = x >> 50 & 1
                    if t in (26, 39):
                        value = x >> (54-t) & 1
                        assert value == (((1-b) & d) ^ (t == 39))
                for upper in (0, 1):
                    z = x | (upper << width)
                    more.add(((z ^ ((z >> 1) | (z >> 2))) % (1 << (width-1)), d))
            width -= 1
            states = more
        for x, d in states:
            expected = {"hold": b, "set0": 0, "set1": 1, "probe": (1-b) & d}
            assert register(x) == expected[op]
            if op == "probe" and register(x):
                assert x & 4095 in {0x355, 0x555, 0xD55}
    for tag in (0x355, 0x555, 0xD55):
        assert all(sense(tag | (i << 12)) for i in range(2048))


def _period_prefix(program):
    cells = []
    for op in reversed(program):
        for edge in reversed(list(_pairs(op))):
            u, v = edge & 1, edge >> 1
            for j, e in enumerate(cells):
                u, v = e ^ (u | v), u
                cells[j] = u
        cells[:0] = [(CODES[op] >> i) & 1 for i in reversed(range(52))]
    return "".join(map(str, cells))


@lru_cache(maxsize=16)
def _stock(program, count):
    """Construct enough of the infinite left half for a finite replay."""
    if not program or any(c not in CODES for c in program):
        raise ValueError("expected a nonempty program")
    if count <= len(program):
        return _period_prefix(program[:count])
    initial = _period_prefix(program)
    n = len(initial)
    # One valid register suffices for all inputs. The controller guards
    # the boundary on every admissible word.
    history = int(initial, 2) | (TAGS[1] << n)
    cells = bytearray(initial, "ascii")
    mask = (1 << (2*n))-1
    while len(cells) < 52*count:
        bit = (evolve(history << 1, n) ^ (history >> (n-1))) & 1
        cells.append(48+bit)
        history = ((history << 1) | bit) & mask
    return cells.decode()


def window(program, word, rounds):
    """The initial cells needed by the observation cone through round N."""
    if rounds < 1:
        raise ValueError("expected a positive number of rounds")
    register(word)
    stock = _stock(tuple(program), rounds+1)
    return Row(stock[::-1]+bits(word, word.bit_length()), -len(stock))


def replay(program, word, rounds, *, backend="auto"):
    """Check every detector tick, each complete word and all probe phases."""
    row = window(program, word, rounds)
    expected, hits = {}, []
    for k in range(rounds+1):
        t = 52*k
        op = program[k % len(program)]
        b = register(word)
        if op == "probe" and b:
            hits.append(t)
        text = bits(CODES[op], 52) + bits(word, word.bit_length()+8)
        expected[t, -52, len(text)] = text
        if k == rounds:
            break
        new = advance(op, word)
        if op == "probe":
            d = sense(word)
            out = (1-b) & d
            assert register(new) == out == ((1-b) & response(word >> 10))
            for offset, site, bit in ((12, 10, d), (26, 2, out), (39, 2, 1-out)):
                expected[t+offset, site, 1] = str(bit)
        word = new
    checks = [(t, -52, 61) for t in range(52*rounds+1)]
    windows = sorted(list(expected)+checks)
    engine, actual = orbits.sample(row, windows, backend)
    reports = []
    for key, raw in zip(windows, actual):
        if key in expected:
            assert raw == expected[key], (key, raw[:75], expected[key][:75])
        elif raw == MARK:
            reports.append(key[0])
    assert reports == hits, (reports, hits)
    return engine, reports


def gate(a, d, *, backend="auto"):
    """Two ordinary reads and two separate register replacement checks."""
    word = distant(a, d)
    count = 111 if a or d else 277
    engine, reports = replay(["probe"], word, count, backend=backend)
    assert reports[0] == (5720 if a else 5772 if d else 14404)
    for _ in range(110):
        word = advance("probe", word)
    assert (register(word), sense(word), response(word >> 10)) == (a, a | d, d)
    for v in (0, 1):
        changed = (word & ~511) | (TAGS[v] & 511)
        assert register(changed) == v
        assert register(advance("probe", changed)) == ((1-v) & d)
        replay(["probe"], changed, 5, backend=backend)
    return engine, reports


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("program", nargs="*", help="probe, hold, set0 or set1")
    cli.add_argument("--memory", type=lambda s: int(s, 0), default=0)
    cli.add_argument("--control", type=int, choices=(0, 1), default=0)
    cli.add_argument("--rounds", type=int, default=20)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--gate", action="store_true", help="replay all four distant inputs")
    args = cli.parse_args()
    if args.gate:
        for a, d in product((0, 1), repeat=2):
            engine, hits = gate(a, d, backend=args.backend)
            print(f"{engine}, inputs {a}{d}, first report at tick {hits[0]}")
    else:
        engine, hits = replay(args.program or ["probe"], load(args.control, args.memory),
                              args.rounds, backend=args.backend)
        print(f"{engine}, reports at ticks {hits}")
