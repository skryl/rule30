"""Run any ordered pair of two-input and three-input Epoch gates.

The address bits A and B increment modulo four on every 24-tick beat.
The first gate writes Y without touching Z. The second gate uses this
new Y together with the updated address to write Z and preserve Y.
There are no intervening edits. Each table pair has one 27-cell program.
"""
from argparse import ArgumentParser
from functools import cache
from itertools import product

from research import REPO_ROOT
from research.general.orbits.orbits import EXE, cone, sample
from research.general.rule30.rule30 import Row


WIND = "00010110110000101101"
DATA = REPO_ROOT / "Rule30" / "BobbinLogicTailPrimeEpochCascadeData.lean"


@cache
def programs():
    text = DATA.read_text().split("def programs : Nat :=", 1)[1]
    packed = int(text.split()[0], 16)
    lanes = tuple((packed >> (31*i)) & ((1 << 31)-1) for i in range(4096))
    if packed >> (31*4096) or any(v & 0x60000003 for v in lanes):
        raise AssertionError("overlap between programs and input sites")
    return tuple(v >> 2 for v in lanes)


def row(f, g, ab, yz, *, extra=0):
    if not (0 <= f < 16 and 0 <= g < 256 and 0 <= ab < 4 and 0 <= yz < 4 and extra >= 0):
        raise ValueError("need two tables, two pairs of bits and an unsigned suffix")
    patch = (15981 | ab << 14 | programs()[f | g << 4] << 16 |
             yz << 43 | extra << 45)
    width = 45+extra.bit_length()
    return Row(f"{patch:0{width}b}", 1-width, right=WIND)


def check(f, g, ab, yz, first, second):
    """Tables are indexed low bit first by A + 2B and A' + 2B' + 4Y'."""
    c = (ab+1) & 3
    y = (yz ^ (f >> ab)) & 1
    z = (yz >> 1) ^ ((g >> (c+4*y)) & 1)
    if first & 3 != c or first >> 29 != y | (yz & 2):
        raise AssertionError(("first command", f, g, ab, yz, first))
    if second & 3 != (c+1) & 3 or second >> 29 != y | z << 1:
        raise AssertionError(("second command", f, g, ab, yz, second))
    return y | z << 1


def replay(f, g, ab, yz, *, extra=0, backend="auto"):
    x = row(f, g, ab, yz, extra=extra)
    engine, (first, second) = sample(x, [(24, -20, 31), (48, 4, 31)], backend)
    return engine, check(f, g, ab, yz, int(first, 2), int(second, 2))


def repeated(yz, laps=4, *, extra=0, backend="auto"):
    """In program 994 the two written cells persist to the next invocation."""
    if laps < 1:
        raise ValueError("need a positive number of laps")
    if backend == "python" or not EXE.is_file():
        raise ValueError("build orbit_fast for the long replay")
    x = row(2, 62, 1, yz, extra=extra)
    ticks = [24*(128*j+t) for j in range(laps) for t in (0, 1, 2)]
    ticks.append(24*128*laps)
    engine, images = sample(x, [(t, t-44, 31) for t in ticks], backend)
    values = [int(v, 2) for v in images]
    visits = []
    for j in range(laps):
        u, v, w, n = values[3*j:3*j+4]
        if (u ^ n) & ((1 << 29)-1):
            raise AssertionError("controller failed to return")
        result = check(2, 62, 1, u >> 29, v, w)
        if result != (n >> 29) or result != ((u >> 29)+1) % 4:
            raise AssertionError("command output failed to enter the next lap")
        visits.append(u >> 29)
    return engine, tuple(visits + [values[-1] >> 29])


def all_programs(backend="auto"):
    """Pack disjoint exact light cones to amortize accelerated runner startup."""
    if backend == "python" or not EXE.is_file():
        raise ValueError("the exhaustive run requires orbit_fast")
    count = 0
    for page in range(64):
        cases = [(i & 15, i >> 4, ab, yz)
                 for i, ab, yz in product(range(64*page, 64*page+64), range(4), range(4))]
        # At tick 48 the 31 outputs occupy sites 4 through 34.
        # Every dependency at tick zero lies in [-44,82], of width 127.
        batch = Row("".join(cone(row(*c), -44, 83) for c in cases), -44)
        windows = [(t, 127*j+t-44, 31) for t in (24, 48) for j in range(len(cases))]
        engine, images = sample(batch, windows, backend)
        if engine == "python":
            raise RuntimeError("build orbit_fast for the exhaustive replay")
        for j, c in enumerate(cases):
            check(*c, int(images[j], 2), int(images[j+len(cases)], 2))
        count += len(cases)
    return engine, count


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--f", type=lambda s: int(s, 0), default=8)
    parser.add_argument("--g", type=lambda s: int(s, 0), default=0xF0)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--all", action="store_true")
    parser.add_argument("--repeat", action="store_true")
    parser.add_argument("--compare", help="output file of epoch_cascade_search")
    args = parser.parse_args()
    if args.compare:
        with open(args.compare) as source:
            if tuple(map(int, source)) != programs():
                raise AssertionError("native search differs from Lean certificate")
        print("all programs agree with the Lean certificate")
    if args.repeat:
        for yz in range(4):
            print(*repeated(yz, backend=args.backend))
    if args.all:
        engine, count = all_programs(args.backend)
        print(engine, count, "assignments checked")
    elif not args.repeat:
        for ab, yz in product(range(4), repeat=2):
            engine, out = replay(args.f, args.g, ab, yz, backend=args.backend)
            print(engine, "address", ab, "Y+2Z", yz, "final Y+2Z", out)
