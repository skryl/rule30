"""Simultaneous Rule 30 gates on a returning tape, with one stationary output."""
from research import REPO_ROOT
from argparse import ArgumentParser
from itertools import product
from pathlib import Path
import re

from research.general.orbits.orbits import sample
from research.quick_library.train.quick_library_train import cycle, encode, inputs, text

WIDTH = 630
OP = (92, 156, 587, 551)
ARGS = (229, 464)
CLOCK = text(0xa34b7, 20)


def layers():
    """Read only the three raw masks per gate from the shared data file."""
    path = REPO_ROOT / "Rule30" / "QuickLibraryProgramData.lean"
    nums = re.findall(r"0x[\da-f]+", path.read_text())
    if len(nums) != 48:
        raise ValueError("expected sixteen rows with three hexadecimal words per row")
    return [tuple(int(x, 16) for x in nums[j:j+3]) for j in range(0, len(nums), 3)]


TABLE = layers()


def record(gate, a, b):
    if not (0 <= gate < 16 and a in (0, 1) and b in (0, 1)):
        raise ValueError("expected a binary gate and two bits")
    raw, left, right = TABLE[gate]
    return raw ^ (a*left) ^ (b*right)


def seed(commands):
    return encode([record(*word) for word in commands], record(0, 0, 0), WIDTH)


def check_header(s, gate, x, y):
    assert sum(int(s[j]) << i for i, j in enumerate(OP)) == gate
    assert tuple(int(s[j]) for j in ARGS) == (x, y)


def check_table():
    """Check the guards, every gate result and the complete clock predicate."""
    for raw, left, right in TABLE:
        assert 0 <= raw < (1 << WIDTH) and not (left & right)
    for gate, x, y in product(range(16), range(2), range(2)):
        initial = record(gate, x, y)
        assert 0 <= initial < (1 << WIDTH)
        check_header(text(initial, WIDTH), gate, x, y)
        assert initial % (1 << 48) == 0x50c1b8e92806
        phases = cycle(initial, 0x50c1b8e92806, WIDTH)
        assert phases[7] >> 343 & 1 == gate >> (2*x+y) & 1
        for t in range(WIDTH):
            j = (13-t) % WIDTH
            word = (phases[t % 15] >> j) & 0xfffff
            assert (word == 0xa34b7) == (t == 7)


def replay(commands, *, backend="auto"):
    """Check the ordinary trajectory from initialization past the blank end."""
    commands = list(commands)
    row = seed(commands)
    n = len(commands)
    requests = [(t, 13, 20) for t in range(WIDTH*(n+1))]
    for i in range(n+1):
        requests.extend([(WIDTH*i, 0, WIDTH), (WIDTH*i+7, 350, 1)])
        requests.append((WIDTH*n, WIDTH*(n-i), WIDTH))
    requests = sorted(set(requests))
    name, obs = sample(row, requests, backend)
    seen = dict(zip(requests, obs))
    hits = [t for t in range(WIDTH*(n+1)) if seen[t, 13, 20] == CLOCK]
    assert hits == [WIDTH*i+7 for i in range(n+1)]
    outputs = []
    for i, (gate, a, b) in enumerate(commands + [(0, 0, 0)]):
        current = seen[WIDTH*i, 0, WIDTH]
        check_header(current, gate, a, b)
        assert current == text(record(gate, a, b), WIDTH)
        assert seen[WIDTH*n, WIDTH*(n-i), WIDTH] == current
        out = int(seen[WIDTH*i+7, 350, 1])
        assert out == gate >> (2*a+b) & 1
        if i < n:
            outputs.append(out)
    return name, outputs


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="?", default="678e")
    parser.add_argument("left", nargs="?", default="1011")
    parser.add_argument("right", nargs="?", default="1110")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    values = inputs(args.left, args.right)
    if len(values) != len(args.program):
        parser.error("supply one input bit per command for each operand")
    commands = [(int(g, 16), a, b) for g, (a, b) in zip(args.program, values)]
    check_table()
    name, outputs = replay(commands, backend=args.backend)
    print("tick  gate  a  b  output")
    for i, ((g, a, b), v) in enumerate(zip(commands, outputs)):
        print(f"{WIDTH*i+7:4}  {g:4x}  {a}  {b}  {v:6}")
    print(f"All gates and clock pulses verified using {name}.")


if __name__ == "__main__":
    main()
