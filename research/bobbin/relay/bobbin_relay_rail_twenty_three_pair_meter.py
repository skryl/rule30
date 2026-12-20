"""A signed pulse balance and a live two-bit state on one Rule 30 orbit.

Each instruction has a direction L or R and four digits for old states
00, 01, 10, 11. A digit 0 subtracts one, 1 holds and 2 adds one.
The program is a finite prefix followed by a periodic instruction stream.
"""
from argparse import ArgumentParser
from functools import lru_cache
import re

from research import REPO_ROOT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


HEADER = 0xE11F847E11F847E11F72CBBF47F
FIELDS = (f"{0x3847:014b}"[::-1], f"{0xE11C7:020b}"[::-1])
STEM = "BobbinRelayRailTwentyThreeParallelFieldPairMeter"
EXAMPLE = "L2002 L0121 L2210 L2011 R0022 R1221 R1002 R2101".split()


@lru_cache(None)
def words(fields=FIELDS):
    """Use the same primitive templates and 162 compositions as the Lean proof."""
    root = REPO_ROOT / "Rule30"
    source = (root / f"{STEM}.lean").read_text()
    parts = re.findall(r'=> parse "([01]+)"', source)
    path = (root / f"{STEM}Path.lean").read_text()
    codes = re.findall(r"0x[0-9a-f]+", path.split("def words : Array Nat")[1].split("]")[0])
    if len(parts) != 11 or len(codes) != 162:
        raise ValueError("unexpected primitive or action table")
    result = []
    for code in codes:
        letters = "".join(parts[int(d, 16)-1] for d in code[2:][::-1])
        raw = "".join(fields[int(c)] for c in letters)
        if len(raw) != 1854 or not raw.startswith(fields[0]):
            raise ValueError("invalid command geometry")
        result.append(raw)
    return tuple(result)


def record(op, *, fields=FIELDS):
    if len(op) != 5 or op[0] not in "LR" or set(op[1:]) - set("012"):
        raise ValueError("expected L or R followed by four digits from 012")
    return words(fields)[81*(op[0] == "R") + int(op[:0:-1], 3)]


def install(ops, pair="00", *, repeat=("L1111",)):
    """The launch differs in only the two operand sites for a fixed script."""
    if pair not in ("00", "01", "10", "11"):
        raise ValueError("expected two binary operands")
    b, h = map(int, pair)
    word = HEADER | (b << 18) | (h << 9)
    cells = f"{word:0108b}"[::-1] + "".join(map(record, ops))
    return Row(cells[::-1], 1-len(cells), "".join(map(record, repeat)))


def window(j, k):
    if min(j, k) < 0:
        raise ValueError("negative stage or pulse index")
    return 77+12*k, -41+12*k-1854*j


def read(row, count, *, backend="auto"):
    """Find the first strobe on each ray. No script or expected states as input.

    The first-arrival theorem bounds the initial search to 100*j..102*j.
    The date relative to pulse 101*j is the signed balance. Two adjacent
    emissions provide the bits even for a negative balance.
    """
    if count < 0:
        raise ValueError("negative command count")
    samples = []
    for j in range(count+1):
        for k in range(100*j, 102*j+1):
            t, site = window(j, k)
            samples.extend([((t-2, site-2, 1), j, k), ((t, site-1, 2), j, k)])
    samples.sort()
    engine, values = sample(row, [x for x, _, _ in samples], backend)
    low = {}
    results = {}
    for (_, j, k), raw in zip(samples, values):
        if j in results:
            continue
        if len(raw) == 1:
            low[j, k] = raw
        elif raw[1] == "1":
            pair = raw[0] + str(1-int(low[j, k]))
            results[j] = (pair, k-101*j)
        elif raw[0] != "0" or low[j, k] != "0":
            raise ValueError("nonblank emission before first strobe")
    if len(results) != count+1:
        raise ValueError("no emission within the first-arrival bound")
    return engine, tuple(results[j] for j in range(count+1))


def clock(row, count, *, backend="auto"):
    """Sample only one physical cell per command. Exact at nonnegative balances."""
    if count < 0:
        raise ValueError("negative command count")
    engine, data = sample(row, [(*window(j, 101*j), 1) for j in range(count+1)], backend)
    return engine, "".join(data)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("ops", nargs="*", default=EXAMPLE)
    parser.add_argument("--pair", default="00", choices=["00", "01", "10", "11"])
    parser.add_argument("--repeat", nargs="+", default=["L1111"])
    parser.add_argument("--extra", type=int, default=0)
    args = parser.parse_args()
    row = install(args.ops, args.pair, repeat=args.repeat)
    count = len(args.ops)+args.extra
    engine, states = read(row, count)
    signals = clock(row, count)[1]
    print(f"{engine}   patch {len(row.data)}   western period {len(row.left)}")
    print(" j   tick     site   BH    balance    zero    next")
    for j, (pair, value) in enumerate(states):
        tick, site = window(j, 101*j+value)
        op = args.ops[j] if j < len(args.ops) else args.repeat[(j-len(args.ops)) % len(args.repeat)]
        flag = signals[j] if value >= 0 else "?"
        print(f"{j:2} {tick:6} {site:8}   {pair} {value:10} {flag:>7}    {op}")


if __name__ == "__main__":
    main()
