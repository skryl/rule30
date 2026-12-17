"""Compile every function of three bits, then replay the unbroken Rule 30 cone."""

from research import REPO_ROOT
from argparse import ArgumentParser
from functools import lru_cache
from pathlib import Path
from re import findall

from research.compass.four_signed.compass_four_signed import inverse
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row

# The finite command witnesses are shared. The replay below supplies its
# own compiler and checks all physical cells on the register trajectories.
PHASES = (131, 112, 536, 515, 352, 472, 1443, 704, 1176)
WIDTHS = (8, 10, 10, 10, 9, 10, 11, 10, 11)
ENTRY = (3, 6, 4, 7, 2, 8, 1, 5)
SPIN = 327684
COMMANDS = ((SPIN,), (371829,)+(SPIN,)*4, (389105,)+(SPIN,)*2)
TICKS = 10296
SHIFT = -4752


@lru_cache(maxsize=1)
def witnesses():
    source = (REPO_ROOT/"Rule30"/"HiddenTileHollyKey.lean").read_text()
    table = source.split("def table : List Nat := [", 1)[1].split("]", 1)[0]
    values = tuple(int(s, 16) for s in findall(r"0x[0-9a-f]+", table))
    if len(values) != 128:
        raise ValueError("expected 128 three-bit command witnesses")
    return values


@lru_cache(maxsize=128)
def commands(a, b, merge):
    if a not in range(8) or b not in range(8) or merge not in (False, True):
        raise ValueError("expected labels between 0 and 7 and one operation bit")
    n = witnesses()[64*int(merge)+8*a+b]
    out = []
    while n > 1:
        n, d = divmod(n, 3)
        out.extend(COMMANDS[d])
    if n != 1 or len(out) != 99:
        raise ValueError("invalid command witness")
    return tuple(out)


def compile_table(f):
    if len(f) != 8 or any(b not in range(8) for b in f):
        raise ValueError("expected eight output values in 0 through 7")
    image = list(range(8))
    for i, b in enumerate(f):
        a = image[i]
        merge = b in image[:i]
        image = [b if v == a else a if v == b and not merge else v for v in image]
        yield commands(a, b, merge), tuple(image)
    if tuple(image) != tuple(f):
        raise AssertionError("incomplete table")


def word(x, n):
    return format(x, f"0{n}b")[::-1]


def packet(i):
    return word(PHASES[ENTRY[i]], WIDTHS[ENTRY[i]])


@lru_cache(maxsize=16)
def lower(fs, backend="auto"):
    high = 0
    for f in fs:
        for qs, _ in compile_table(f):
            for q in qs:
                high = _evolve((high << 19) | q, 13)
    return inverse(TICKS*len(fs), word(high, 19*792*len(fs)), backend) if fs else ""


def board(fs, i, backend="auto", right="0"):
    if i not in range(8):
        raise ValueError("expected an incoming value between 0 and 7")
    tape = lower(tuple(map(tuple, fs)), backend)
    return Row(tape+packet(i), -len(tape), right=right)


def replay(fs, i=0, backend="auto", right="0"):
    """Follow one raw orbit through the eight register boundaries per map."""
    fs = tuple(map(tuple, fs))
    row = board(fs, i, backend, right)
    ticks = [(0, 0, len(packet(i)))]
    expected = [packet(i)]
    for j, f in enumerate(fs):
        for k, (_, partial) in enumerate(compile_table(f), 1):
            v = packet(partial[i])
            ticks.append((TICKS*j+1287*k, SHIFT*j-594*k, len(v)))
            expected.append(v)
        i = f[i]
    _, observed = sample(row, ticks, backend)
    if observed != expected:
        raise AssertionError(next((item, a, b) for item, a, b in
                                  zip(ticks, observed, expected) if a != b))
    return tuple(int(p[4]+p[6]+p[7], 2) for p in observed[::8])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("value", type=int)
    parser.add_argument("table", nargs="+", help="eight digits, each between 0 and 7")
    args = parser.parse_args()
    print(" -> ".join(format(v, "03b") for v in
                      replay([tuple(map(int, f)) for f in args.table], args.value)))


if __name__ == "__main__":
    main()
