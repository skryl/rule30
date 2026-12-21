"""Compile and replay finite lists of address-selecting 168-tick instructions.

Instruction (g,h) replaces C by g(U,C), then writes h(U,C) using the new
C. The operand U is one fixed independent bit for the whole program.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_fork as fork
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_west as west
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row

# Each pair is hexadecimal. Low truth-table index is the fixed operand.
EXAMPLE = ((12, 7), (3, 6), (6, 14), (7, 9))


def value(g, u, c):
    if g not in range(16) or u not in (0, 1) or c not in (0, 1):
        raise ValueError("expected hexadecimal gate and two operands")
    return (g >> (u+2*c)) & 1


@lru_cache(maxsize=8)
def history(a, b, backend):
    if backend == "python" or not EXE.is_file():
        raise ValueError("build orbit_fast to measure the program history")
    y = fork.program(a, b, 0)
    _, words = sample(y, [(t, 63-t, 2) for t in range(162)], backend)
    return tuple((int(r), int(s)) for r, s in words)


def packet(g, h, u, backend):
    low, high = value(g, u, 0), value(g, u, 1)
    lead = ((1-high, int(low == high)),)+((0, 0),)*5
    return lead+history(value(h, u, 0), value(h, u, 1), backend)


@lru_cache(maxsize=8)
def goal(p, u, backend, full, tail):
    commands = [q for g, h in p for q in packet(g, h, u, backend)]
    n = 36*len(commands) if full else 2*(len(commands)+tail)
    # Work from address 64 toward the west. The newly written prefix
    # depends on the instructions and U only, never on the formula.
    z = [(fork.CONTROL >> j) & 1 for j in reversed(range(65))]
    z += [(fork.STOCK >> ((-1-j) % 36)) & 1 for j in range(n)]
    for a, b in reversed(commands):
        for j, y in enumerate(z):
            z[j] = b
            a, b = y ^ (a | b), a
    return Row("".join(map(str, reversed(z)))+"0", -n, f"{fork.STOCK:036b}")


def install(formula, values, p, u, backend="auto", *, full=False, tail=36):
    if tail < 0 or u not in (0, 1):
        raise ValueError("expected nonnegative postlude and one operand")
    z = west.source(formula, values)
    width = 168*len(p)
    target = goal(tuple(p), u, backend, full, tail)
    phase = f"{fork.BEFORE:036b}"[::-1]
    length = 65+34*z.tick+36*width if full else 66+2*(width+tail)
    engine, row = z.place(target, 65, length, phase[0]+phase[:0:-1] if full else "0", backend)
    return engine, row, z.tick


def run(formula, values, program, u, backend="auto", *, full=False):
    p = tuple(program)
    engine, x, start = install(formula, values, p, u, backend, full=full)
    windows = [(start, 65-start, 1)]
    for i in range(len(p)):
        t = start+168*i
        windows.extend((t+s, 65-t-s, 60) for s in (156, 157, 158, 168))
    end = start+168*len(p)
    windows.extend((end+s, -end-s, 122) for s in range(0, 37, 6))
    read, rows = sample(x, windows, backend)
    c = west.reference(formula, values)
    if read != engine or int(rows[0]) != c:
        raise AssertionError("formula replay mismatch")
    result = []
    for i, (g, h) in enumerate(p):
        first, second, third, final = rows[4*i+1:4*i+5]
        b = value(g, u, c)
        d = value(h, u, b)
        off = fork.SLOTS[b][1]-65
        for w in (first, final):
            if tuple(map(int, (w[0], w[50], w[56], w[off]))) != (b, b & d, d, d):
                raise AssertionError(("issued cells", i, w, b, d))
        if int(second[off+2]) != 1-d or int(third[off+3]) != d*(1-int(second[off+3])):
            raise AssertionError(("controlled reset", i))
        result.append((c, b, d, off+65))
        c = int(final[0])
    if result:
        for i, w in enumerate(rows[1+4*len(p):]):
            if int(w[65]) != c or int(w[121]) != (d ^ (i % 2)):
                raise AssertionError(("postlude", i))
    return engine, start, end, result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--program", nargs="+", default=["c7", "36", "6e", "79"])
    parser.add_argument("--backend", default="auto", choices=("auto", "avx2", "avx512"))
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    p = tuple((int(a, 16), int(b, 16)) for a, b in args.program)
    for u, c in product(range(2), repeat=2):
        print(u, run("x", {"x": c}, p, u, args.backend, full=args.full))


if __name__ == "__main__":
    main()
