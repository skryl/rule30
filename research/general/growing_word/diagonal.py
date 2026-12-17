"""Exact ordinary Rule 30 replays for the growing diagonal word and 16 gates."""

from research import REPO_ROOT
import argparse
from pathlib import Path
import subprocess

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

BASE = "00011001011110"  # from site 0 to the left
STOCK = "0211322"
PERM = ("0321", "1230", "3210", "3210")
GATES = (1739200, 1855626, 1705160, 1740360, 1740034, 1857354, 1705152,
         1740352, 1740040, 1857348, 1851850, 1784520, 1740036, 1784904,
         1784456, 1784448)


def digits(w):
    if set(w) - set("0123"):
        raise ValueError("digits must be 0 through 3")
    return w


def pad(w):
    return digits(w) + "3" + "0" * ((-len(w)-2) % 7) + "1"


def advance(w):
    """The proved finite-word map. Used to check the orbit, never to drive it."""
    q = 0
    out = []
    for x in digits(w):
        q = int(PERM[q][int(x)])
        out.append(str(q))
    return "".join(out) + ("0222", "1322", "3122", "3122")[q]


def previous(w):
    if len(w) < 4:
        raise ValueError("a scan output must contain at least four digits")
    q = 0
    inp = []
    for y in digits(w)[:-4]:
        inp.append(str(PERM[q].index(y)))
        q = int(y)
    if w[-4:] != ("0222", "1322", "3122", "3122")[q]:
        raise ValueError("invalid final block")
    return "".join(inp)


def compile_aligned(w):
    """Undo one carrier layer per digit. All coordinates beyond the patch are fixed."""
    if len(digits(w)) % 7:
        raise ValueError("expected an aligned word")
    row = bytearray(map(int, BASE)) * len(w)
    for d in reversed(w):
        q = int(d)
        for i, bit in enumerate(row):
            row[i] = q & 1
            q = 2 * (bit ^ bool(q)) + (q >> 1)
    return Row("".join(map(str, reversed(row))), 1-len(row), BASE, "0")


def seed(w):
    return compile_aligned(pad(w))


def replay(w, steps=7, backend="auto"):
    """Sample digit pairs and independently check each seventh whole-row recoding."""
    if steps < 0:
        raise ValueError("steps must be nonnegative")
    x = seed(w)
    expected = [pad(w)]
    for _ in range(steps):
        expected.append(advance(expected[-1]))
    probes = []
    for n, word in enumerate(expected):
        for i, d in enumerate(word + STOCK * 2):
            probes.append((n+i, n-i-1, 2, f"{int(d):02b}"))
        if n % 7 == 0:
            y = compile_aligned(word)
            probes.append((n, n+y.start-14, len(y.data)+15,
                           BASE[::-1] + y.data + "0"))
    probes.sort()
    runner, reads = sample(x, [p[:3] for p in probes], backend)
    for (tick, site, _, wanted), actual in zip(probes, reads):
        if actual != wanted:
            raise AssertionError((tick, site, wanted, actual))
    return runner, expected


def gate(g, a, b):
    if not 0 <= g < 16 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("one hex opcode and two bits required")
    # The left period in phase four begins with bit 22 of the repeated word.
    left = "".join(str((0x2987 >> (j % 14)) & 1) for j in range(22, 36))
    return Row(f"{GATES[g] | a << 4 | b << 5:022b}", -21, left, "0")


def report(g, a, b, count=5, flip=None, backend="auto"):
    """Pairs of reads at the boundary. A diagnostic changes one cell after reading."""
    if count < 1 or (flip is not None and not 0 <= flip < count):
        raise ValueError("invalid report count or flip index")
    x = gate(g, a, b)
    edit = None if flip is None else (12 + 5*flip, -11 - 3*flip)
    windows = [(11+5*n+r, -10-3*n-r, 1) for n in range(count) for r in (0, 1)]
    runner, bits = sample(x, windows, backend, flip=edit)
    out = []
    for n in range(count):
        v = (g >> (a+2*b)) & 1
        v ^= flip is not None and n > flip
        lo, hi = map(int, bits[2*n:2*n+2])
        if (lo, hi) != (1-v, v):
            raise AssertionError((g, a, b, n, flip, lo, hi, v))
        out.append((12 + 5*n, -11 - 3*n, hi))
    return runner, out


def search(backend="auto"):
    """Exhaust all 2^22 patches, looking for shared raw input positions."""
    exe = REPO_ROOT.joinpath("diagonal_fast")
    result = subprocess.run([exe, backend, "22", "10"], check=True, text=True,
                            capture_output=True)
    header, *rows = result.stdout.splitlines()
    line = next(row for row in rows if row.startswith("shared 16 "))
    i, j, *codes = map(int, line.split()[2:])
    if (i, j, tuple(codes)) != (4, 5, GATES):
        raise AssertionError(line)
    return header, line


def main():
    p = argparse.ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group()
    group.add_argument("--word", help="base-four payload, including the empty string")
    group.add_argument("--gate", help="one hex opcode and A B, for example 711")
    group.add_argument("--search", action="store_true", help="repeat the 22-cell gate search")
    p.add_argument("--steps", type=int, default=7)
    p.add_argument("--flip", type=int, help="change one gate answer at this report, counting from 0")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    if args.flip is not None and args.gate is None:
        p.error("--flip is only for --gate")
    if args.search:
        print(*search(args.backend), sep="\n")
    elif args.gate is not None:
        if len(args.gate) != 3 or set(args.gate[1:]) - {"0", "1"}:
            p.error("expected an opcode and two input bits")
        runner, results = report(int(args.gate[0], 16), *map(int, args.gate[1:]),
                                 args.steps, args.flip, args.backend)
        print(runner, "tick site answer")
        for row in results:
            print(*row)
    else:
        word = args.word if args.word is not None else "1023"
        runner, states = replay(word, args.steps, args.backend)
        print(runner, "scan length word")
        for n, u in enumerate(states):
            print(n, len(u), u)


if __name__ == "__main__":
    main()
