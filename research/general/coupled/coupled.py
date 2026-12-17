"""Replay a 4096-command autonomous processor with two writable registers."""
from research import REPO_ROOT
import argparse
from pathlib import Path
import re

from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row

TICKS = 1024
WIDTH = 42
DOWN, UP, SWING = 0x011, 0x101, 0x415
SOURCE = REPO_ROOT.joinpath("Rule30") / "CoupledCPU.lean"
COLUMNS = tuple(int(v, 16) for v in re.findall(r"^  \| \d+ => 0x([0-9a-f]+)$",
                                               SOURCE.read_text().split("def program")[0], re.M))
assert len(COLUMNS) == 38


def state(op, x, y):
    if not 0 <= op < 4096 or not 0 <= x < 4 or not 0 <= y < 4:
        raise ValueError("expected a 12-bit program and two two-bit registers")
    bits = [v >> op & 1 for v in COLUMNS]
    return "".join(map(str, [y >> 1, bits[1], y & 1, bits[0], x >> 1, x & 1]+bits[2:]))


def step(op, x, y):
    a = op >> x & 1
    b = op >> (4+x+4*(y & 1)) & 1
    return (x-1) % 4, y ^ a ^ (b << 1)


def run(op, x, y, count=8, backend="auto"):
    """Every returned 42-cell row comes from a single physical run."""
    row = Row(state(op, x, y))
    windows = [(k*TICKS, k*TICKS, WIDTH) for k in range(count+1)]
    _, observations = sample(row, windows, backend)
    for k, raw in enumerate(observations):
        assert raw == state(op, x, y)
        yield k*TICKS, x, y, raw
        x, y = step(op, x, y)


def compare(initial_y, groups=4, backend="auto"):
    """Flip just Y's low bit after the first decrement."""
    _, x, y, raw = list(run(SWING, 0, initial_y, 1, backend))[1]
    alt = state(SWING, x, y ^ 1)
    assert [i for i, (a, b) in enumerate(zip(raw, alt)) if a != b] == [2]
    # Both right half-lines end in zeros. The discarded left half-line
    # cannot enter any of the queried cones.
    normal = list(run(SWING, x, y, 4*groups, backend))
    changed = list(run(SWING, x, y ^ 1, 4*groups, backend))
    for k in range(groups):
        i = 4*k+1
        assert normal[i][1] == changed[i][1] == 2
        assert normal[i][2] >> 1 == changed[i][2] >> 1
        assert normal[i+1][2] >> 1 != changed[i+1][2] >> 1
        yield (i+2)*TICKS, normal[i+1][2], changed[i+1][2]


def check(op):
    """Sixteen packed lanes cover every input in one program."""
    def transpose(states):
        return packed("".join(map("".join, zip(*states))))
    choices = [(x, y) for y in range(4) for x in range(4)]
    a = transpose(state(op, x, y) for x, y in choices)
    b = transpose(state(op, *step(op, x, y)) for x, y in choices)
    for _ in range(TICKS):
        a ^= (a >> 16) | (a >> 32)
    assert a == b


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("op", nargs="?", default="415", type=lambda x: int(x, 16))
    parser.add_argument("x", nargs="?", default=0, type=int)
    parser.add_argument("y", nargs="?", default=0, type=int)
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "avx512", "avx2", "scalar", "python"])
    parser.add_argument("--compare", action="store_true")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        for op in range(4096):
            check(op)
        print("Verified 65,536 initial register and program combinations")
    elif args.compare:
        print("    tick  ordinary Y  edited Y")
        for t, a, b in compare(args.y, args.rounds, args.backend):
            print(f"{t:8d}  {a:10d}  {b:8d}")
    else:
        print("    tick  X  Y  raw cells")
        for t, x, y, raw in run(args.op, args.x, args.y, args.rounds, args.backend):
            print(f"{t:8d}  {x}  {y}  {raw}")
