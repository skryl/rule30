"""Cyclic binary instructions from temporal columns. Replay the actual data rays."""
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import re
from subprocess import run

from research import REPO_ROOT
from research.general.orbits.orbits import EXE, suffix
from research.general.rule30.rule30 import Row


def rotate(p, t):
    return ((p >> t) | (p << (8-t))) & 255


def stock():
    file = REPO_ROOT / "Rule30/CouplerStripeSelectBankVoteEastRulerProgramDriveByteCode.lean"
    return {int(p): int(u, 16) for p, u in re.findall(r"\| (\d+) => 0x([0-9a-f]+)", file.read_text())}


def compile_table():
    """Choose a cyclic class and phase, independently of both data bits."""
    table = {}
    for p, start in stock().items():
        x = start
        for i in range(8):
            table.setdefault(rotate(p, i), x)
            for _ in range(16):
                x ^= (x >> 1) | (x >> 2)
        if x != start:
            raise AssertionError(("return", p))
    if set(table) != set(range(256)) or max(x.bit_length() for x in table.values()) != 437:
        raise AssertionError("incomplete program table")
    return table


def regenerate(executable, backend="auto"):
    result = run([Path(executable).resolve(), backend], capture_output=True, check=True, text=True)
    table = {int(p): int(bits, 2) for p, bits in map(str.split, result.stdout.splitlines())}
    if table != compile_table():
        raise AssertionError("native search differs from the Lean controller")
    return result.stderr.strip()


def replay(backend="auto", rounds=2):
    if not EXE.is_file() or backend not in ("auto", "avx2", "avx512"):
        raise ValueError("build orbit_fast and select a native backend")
    if rounds < 1:
        raise ValueError("expected at least one full cycle")
    table = compile_table()
    # Pack disjoint finite cones for the independent launches. Each cone
    # starts once and measures all later data and control bits on that run.
    width = 439
    stop = 128*rounds
    stride = width+2*stop
    cases = list(product(range(256), (0, 1), (0, 1)))
    for start in range(0, len(cases), 64):
        batch = cases[start:start+64]
        data = "".join(format(4*table[p]+2*f+g, f"0{stride}b")[::-1] for p, f, g in batch)
        queries = [(t, stride*i+t, width) for t in range(0, stop+1, 16) for i in range(len(batch))]
        engine, samples = suffix(Row(data), queries, backend)
        for i, (p, f, g) in enumerate(batch):
            for m, bits in enumerate(samples[i::len(batch)]):
                word = int(bits[::-1], 2)
                if word & 3 != 2*f+g:
                    raise AssertionError(("register", p, m))
                if m % 8 == 0 and word >> 2 != table[p]:
                    raise AssertionError(("controller", p, m))
                if (p >> (m % 8)) & 1:
                    g ^= f ^ 1
                else:
                    f, g = 1-f, 1-g
    return engine, len(cases), rounds


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--search")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2"), default="auto")
    parser.add_argument("--rounds", type=int, default=2)
    args = parser.parse_args()
    if args.search:
        print(regenerate(args.search, args.backend))
    name, size, count = replay(args.backend, args.rounds)
    print(name, size, "launches", count, "cycles")
