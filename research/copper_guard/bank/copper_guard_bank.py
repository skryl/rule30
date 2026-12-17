"""Finite lookup at a table-wide generated contact.

The optional native runner evolves four moving suffixes for an entire
period. The independent detector check uses a short local relay only.
The full mount, infinite continuation and all tables are Lean results.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from subprocess import check_output

from research.compass.tally.compass_tally import evolve
from research.copper_guard.march.copper_guard_march import replay
from research.copper.twice.copper_twice import age
from research.coupler.overview.coupler import PHASE
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, Row, binary
from research.watch_head_canal.overview.watch_head_canal import COLUMNS


def code(t):
    return "".join("0"+b+"010" for b in binary(t))


def inverse(t):
    return code(t).translate(str.maketrans("01", "10"))


def output(t):
    return ("1101" if t[0] == "1" else "0011")+inverse(t[1:])


def extra(t):
    return "".join(output(t[i:])+"10" for i in range(len(t)))


def program(t):
    stages = tuple(w for i in range(len(binary(t))) for w in (output(t[i:]), "", "1", "", "0"))
    room = len(extra(t))
    return Program(stages+("1"*(len(stages)+1+room),)+("",)*room)


def request(t, i):
    if not 0 <= i < len(binary(t)):
        raise ValueError("address outside table")
    return code(t[:i])+"1"


def period(t):
    half = (len("".join(program(t).rules))+1)//2
    return 1 << (half+half.bit_length())


def delay(t):
    return age(0, inverse(t))-4


@dataclass(frozen=True)
class Contact:
    word: str
    first: str
    second: str
    elapsed: int
    tick: int
    phase: int
    drained: int | None
    origin: int
    due: int


def source(t, i):
    """Replay through the first empty or one full program sweep."""
    word = request(t, i)
    k = len(word)
    p = program(t)
    width = len(p.rules)
    F = 5*len(t)
    states = list(p.states(word, width))
    lead = output(t[i:])
    repeat = ("10" if t[i] == "1" else "0")+extra(t[i+1:])
    if states[k] != (k, lead) or states[F] != (F, repeat):
        raise AssertionError("generated heading or second scan")
    if lead[0] != t[i] or repeat[0] != t[i]:
        raise AssertionError("wrong head")
    elapsed = age(k, lead)-age(0, word)
    if elapsed != delay(t):
        raise AssertionError("different timing")
    stride = period(t)
    tick = stride*elapsed
    links = tick+1+13*stride*age(width, "")
    due = tick+72+129*links
    drained = None
    if t[i] == "0":
        stop = F+1+len(extra(t[i+1:]))
        if len(states) != stop+1 or states[-1][1]:
            raise AssertionError("incorrect empty command")
        drained = stride*(age(stop, "")-age(0, word))
        if drained > due:
            raise AssertionError("early receiver")
    else:
        if len(states) != width+1 or not states[-1][1] or "1" not in states[-1][1][F::width]:
            raise AssertionError("no protected one")
    return Contact(word, lead, repeat, elapsed, tick, k, drained, 31+41*links, due)


def exhaustive(limit):
    checked = 0
    for m in range(1, limit+1):
        for t in map("".join, product("01", repeat=m)):
            contacts = [source(t, i) for i in range(m)]
            if len({(x.tick, x.origin, x.due) for x in contacts}) != 1:
                raise AssertionError("geometry changed by address")
            checked += m
    return checked


def strip(t):
    """The 128-cell right-moving suffix starting with the phase-four wall."""
    h = "".join(program(t).rules)
    if not 1 <= len(h) < 128:
        raise ValueError("header too large")
    d = 128-len(h)
    x = int(h[::-1], 2) << d
    return x | sum(((COLUMNS[i] >> PHASE) & 1) << (d-1-i) for i in range(d))


def native_input(m):
    if m not in (1, 2):
        raise ValueError("native replay supports tables of length one or two")
    tables = list(map("".join, product("01", repeat=m)))
    head = tables[0]
    steps = 1 << (5*(m-1)+3)
    args = [period(head), steps]
    for t in (tables*2)[:4]:
        if len(request(t, m-1))+2 != steps.bit_length()-1 or period(t) != args[0]:
            raise AssertionError("incompatible strip")
        x = strip(t)
        args.extend((x % (1 << 64), x >> 64))
    return tables, " ".join(map(str, args))+"\n"


def traces(m, binary_path=None):
    tables, args = native_input(m)
    stride, steps = map(int, args.split()[:2])
    if binary_path is None:
        if m == 2:
            raise ValueError("build native/copper_guard_bank.cpp for the longer period")
        for t in tables:
            values = [strip(t)]
            for _ in range(steps):
                values.append(evolve(values[-1], stride))
            yield t, values
        return
    text = check_output([Path(binary_path).resolve()], text=True, input=args)
    yield from unpack(m, text)


def unpack(m, text):
    tables, args = native_input(m)
    steps = int(args.split()[1])
    matrix = [list(map(int, s.split())) for s in text.splitlines()]
    if len(matrix) != steps+1 or any(len(r) != 8 for r in matrix):
        raise ValueError("incomplete moving periods")
    for j, t in enumerate(tables):
        yield t, [r[2*j] | (r[2*j+1] << 64) for r in matrix]


def suffix(t, i, rows):
    """Check half-period flips and calibrate only through this tap.

    The remaining calibration steps act strictly below the retained
    suffix. Every use of modular time here follows a checked return.
    """
    contact = source(t, i)
    k = len(contact.word)
    if rows[0] != strip(t):
        raise AssertionError("initial strip mismatch")
    base = 128-len("".join(program(t).rules))
    bias = 0
    for j in range(k+1):
        half = 2 << j
        tap = (rows[0] ^ rows[half]).bit_length()-1
        if not 0 <= tap < base or rows[2*half] >> tap != rows[0] >> tap:
            raise AssertionError("cut or return")
        if any((rows[u] ^ rows[u+half]) >> tap != 1 for u in range(half)):
            raise AssertionError("half-period flip")
        if (rows[bias+(1 << j)] >> tap) & 1 == 0:
            bias += half
    date = bias+age(0, contact.word)
    initial = rows[date % (2*half)] >> tap
    final = rows[(date+contact.elapsed) % (2*half)] >> tap
    if final & 1 != int(t[i]):
        raise AssertionError("raw generated head")
    return tap-base, initial, final


def independent(t, rows, binary_path=None):
    """Independent first 2,048 ticks of the 128-cell moving suffix."""
    x = strip(t)
    if x != rows[0]:
        raise AssertionError("wrong sample")
    ticks = (0, 1, 16, 127, 2048)
    mode, words = sample(Row(f"{x:0128b}"[::-1]), [(j, j, 128) for j in ticks])
    if any(int(w[::-1], 2) != evolve(x, j) for w, j in zip(words, ticks)):
        raise AssertionError("independent dynamics mismatch")
    if binary_path is not None:
        tables, args = native_input(len(t))
        args = "2048 1 "+" ".join(args.split()[2:])+"\n"
        text = check_output([Path(binary_path).resolve()], text=True, input=args)
        j = 2*tables.index(t)
        end = list(map(int, text.splitlines()[-1].split()))
        if int(words[-1][::-1], 2) != (end[j] | (end[j+1] << 64)):
            raise AssertionError("native disagreement")
    return mode


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--native", help="compiled native/copper_guard_bank.cpp")
    parser.add_argument("--limit", type=int, default=8)
    args = parser.parse_args()
    print("source/address pairs", exhaustive(args.limit))
    for m in range(1, 3 if args.native else 2):
        for t, rows in traces(m, args.native):
            if EXE.is_file():
                print("independent prefix", t, independent(t, rows, args.native))
            for i in range(m):
                ray, first, last = suffix(t, i, rows)
                print(t, i, ray, first, last, "sender", replay(last),
                      "diagnostic", replay(last, edit=True))
