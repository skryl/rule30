"""A 168-cell repeating instruction store for a growing register.

Programs of length two can use any of eight affine commands. Four
and eight slots each have their own two-command alphabet. The length
two and four programs also preserve the Epoch tag. The program, its
phase and the register all advance on an unedited physical row.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.bobbin.logic_return.bobbin_logic_return_tail_prime import Q, _feed
from research.bobbin.logic_return.bobbin_logic_return_tail_prime_epoch_turn import WIND
from research.general.grid_revisit.grid_revisit_visit import feed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

WIDTH = 168
SIZES = {2: 64, 4: 16, 8: 256}

# The least rotation of each program and its raw initial word. Other
# rotations are computed by ordinary 24-tick updates of these cells.
BASE = {
    2: {
        0: 0x3e28f8a3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        1: 0xf68eeea3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        2: 0xd97e68f8ba8f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        3: 0x0da8f8a3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        4: 0xb6723e2ea3e2ea3e2ea3e2ea3e28f8a3e28f8a3e28,
        5: 0xd3183e2ea3e2ea3e2ea3e2ea3e28f8a3e28f8a3e28,
        6: 0xe10512cffa8f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        7: 0xd72c0a68ba8f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        9: 0x03183ea3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        10: 0x0c03183ea3e2ea3e2ea3e2ea3e28f8a3e28f8a3e28,
        11: 0x2bfe2ea3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        12: 0xb5183e2ea3e2ea3e2ea3e2ea3e28f8a3e28f8a3e28,
        13: 0xf4b9aea3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        14: 0x55f5a8f8ba8f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        15: 0x57c6ac43e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        18: 0xeba8f8a3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        19: 0x55fe97f8ba8f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        20: 0x58b27ea3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        21: 0x6d413418a8c2ea3e2ea3e2ea3e28f8a3e28f8a3e28,
        22: 0xd6727ea3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        23: 0xfb1f183ea3e2ea3e2ea3e2ea3e28f8a3e28f8a3e28,
        27: 0x35a8f8a3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        28: 0xdf183e2ea3e2ea3e2ea3e2ea3e28f8a3e28f8a3e28,
        29: 0x1c65bea3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        30: 0xc6ec943ea3e2ea3e2ea3e2ea3e28f8a3e28f8a3e28,
        31: 0x63b4f8a3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        36: 0x9fa8f8a3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        37: 0x9ffe2ea3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        38: 0xe4d7fa5fe28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        39: 0x1effa8f8ba8f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        45: 0xb43a2ea3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        46: 0xf084eacf5a8f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        47: 0x8981c8efe28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        54: 0x2868f8a3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        55: 0x82b346a3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        63: 0x7fa8f8a3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
    },
    4: {
        0: 0x35a8f8a3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
        1: 0xfe66732cb2d4c449c9f08ddacd6a3e2ea3e2ea3e28,
        3: 0x77adbc4a7e98eeba8f8ba8f8ba8f8ba8f8ba8f8ba8,
        5: 0xc6ec943ea3e2ea3e2ea3e2ea3e28f8a3e28f8a3e28,
        7: 0x822b3c67bf71b6ad43adbbc9fa8f8ba8f8ba8f8ba8,
        15: 0x2868f8a3e28f8a3e2ea3e2ea3e28f8a3e28f8a3e28,
    },
    8: {
        0: 0x13e2ea3e2ea3e2ea3e2ea3e2ea3e2ea3e28f8a3e28,
        1: 0x62c85971142ea3e2ea3e2ea3e2ea3e2ea3e2ea3e28,
        3: 0x93209f3580acc60fa8f8ba8f8ba8f8a3e28f8a3e28,
        5: 0x650c3263781afff8a3e28f8a3e28f8a3e28f8a3e28,
        7: 0x8db2e9a679768ba8f8ba8f8a3e28f8a3e28f8a3e28,
        9: 0x91d0ee311ab10f8ba8f8ba8f8ba8f8a3e28f8a3e28,
        11: 0x1219a6e8fe83e2ea3e2ea3e2ea3e2ea3e28f8a3e28,
        13: 0xaaa11c78ba8f8ba8f8ba8f8a3e28f8a3e28f8a3e28,
        15: 0x027c34335fe97f8ba8f8ba8f8ba8f8a3e28f8a3e28,
        17: 0x49eea3e2ea3e28f8a3e28f8a3e28f8a3e28f8a3e28,
        19: 0xdf08cb029a2ea3e2ea3e2ea3e2ea3e2ea3e2ea3e28,
        21: 0x8b8365fe2ea3e2ea3e2ea3e2ea3e2ea3e28f8a3e28,
        23: 0x35917d39a238bc2ea3e28f8a3e28f8a3e28f8a3e28,
        25: 0x467e72a68f8ba8f8a3e28f8a3e28f8a3e28f8a3e28,
        27: 0x702dc9878de2bfa8f8ba8f8a3e28f8a3e28f8a3e28,
        29: 0xf8b2152a8eeea3e2ea3e2ea3e2ea3e2ea3e2ea3e28,
        31: 0xa5012ec51478ba8f8ba8f8ba8f8ba8f8ba8f8a3e28,
        37: 0x6e9e53fa5fe2ea3e2ea3e2ea3e28f8a3e28f8a3e28,
        39: 0x401e20fa8f8ba8f8a3e28f8a3e28f8a3e28f8a3e28,
        43: 0x6b84d202ea3e28f8a3e28f8a3e28f8a3e28f8a3e28,
        45: 0xfe8f297fa92aea3e2ea3e2ea3e28f8a3e28f8a3e28,
        47: 0xef5a51aea3e2ea3e2ea3e2ea3e28f8a3e28f8a3e28,
        51: 0xfeea3e2ea3e2ea3e2ea3e2ea3e28f8a3e28f8a3e28,
        53: 0x0cb0c1745358fe2ea3e28f8a3e28f8a3e28f8a3e28,
        55: 0xd9365350f8ba8f8ba8f8ba8f8ba8f8a3e28f8a3e28,
        59: 0x25c6571bea3e28f8a3e28f8a3e28f8a3e28f8a3e28,
        61: 0x057bbffe2ea3e2ea3e2ea3e2ea3e2ea3e28f8a3e28,
        63: 0x005ae78ba8f8ba8f8ba8f8ba8f8ba8f8ba8f8a3e28,
        85: 0xb3f8ba8f8a3e28f8a3e28f8a3e28f8a3e28f8a3e28,
        87: 0xfe531065bea3e2ea3e2ea3e2ea3e2ea3e28f8a3e28,
        91: 0x1e526b8ce3e2eeea3e2ea3e2ea3e2ea3e28f8a3e28,
        95: 0x4de562b1c040e8ba8f8ba8f8ba8f8ba8f8ba8f8ba8,
        111: 0x49cf0a0dba8f8ba8f8ba8f8a3e28f8a3e28f8a3e28,
        119: 0x8dea3e2ea3e2ea3e2ea3e2ea3e28f8a3e28f8a3e28,
        127: 0x782a0bb39bca3f8ba8f8ba8f8ba8f8a3e28f8a3e28,
        255: 0xbba8f8ba8f8ba8f8a3e28f8a3e28f8a3e28f8a3e28,
    },
}


def rotate(length, value):
    """The first command is in the low bits."""
    if length == 2:
        return value//8+8*(value % 8)
    return value//2+((value % 2) << (length-1))


def opcode(length, value):
    if length == 2:
        return value % 8
    if length == 4:
        return 6 if value % 2 else 3
    return 5+value % 2


def apply(op, word):
    """The two-bit affine register operation."""
    x, y = word & 1, word >> 1 & 1
    return (x ^ (op & 1)) | ((y ^ (op >> 1 & 1) ^ (x & (op >> 2))) << 1)


def tag(word):
    return (word & 7).bit_count() % 2


@cache
def compile_word(length, value):
    if length not in SIZES or not 0 <= value < SIZES[length]:
        raise ValueError("invalid program")
    v = value
    for i in range(length):
        if v in BASE[length]:
            raw = BASE[length][v]
            _, result = _feed(WIDTH, raw, map(int, Q*(2*((length-i) % length))))
            return result
        v = rotate(length, v)
    raise AssertionError("missing rotation")


@cache
def trace(length, value):
    raw = compile_word(length, value)
    out, end = _feed(WIDTH, raw, map(int, Q*2))
    if end != compile_word(length, rotate(length, value)):
        raise AssertionError("program failed to rotate")
    return "".join(map(str, out))


def verify():
    """Check all program transitions and all low operand values."""
    for size, count in SIZES.items():
        for value in range(count):
            q = trace(size, value)
            for seed in range(8):
                got = feed(seed, q)
                if got & 3 != apply(opcode(size, value), seed):
                    raise AssertionError(("wrong operation", size, value, seed))
                if size != 8 and tag(got) != tag(seed):
                    raise AssertionError(("lost tag", size, value, seed))


def board(length, value, seed, width):
    if width < 3 or not 0 <= seed < (1 << width):
        raise ValueError("need a register of at least three cells")
    raw = compile_word(length, value)
    return Row(f"{seed:0{width}b}{raw:0{WIDTH}b}", 1-WIDTH-width, "0", WIND)


@dataclass(frozen=True)
class Beat:
    index: int
    program: int
    instruction: int
    register: int


def replay(length, value, seed=0, width=64, beats=16, *, backend="auto"):
    """Read the entire program and register at each beat."""
    if beats < 1:
        raise ValueError("need a positive beat count")
    row = board(length, value, seed, width)
    span = WIDTH+width
    windows = [(24*j, 24*j+1-span, span) for j in range(beats+1)]
    engine, samples = sample(row, windows, backend)
    reports = []
    mask = (1 << width)-1
    for i, sample_bits in enumerate(samples):
        actual = int(sample_bits, 2)
        if actual != (seed << WIDTH) | compile_word(length, value):
            raise AssertionError(("wrong physical state", length, value, i))
        op = opcode(length, value)
        reports.append(Beat(i, value, op, seed))
        nxt = feed(seed, trace(length, value)) & mask
        if nxt & 3 != apply(op, seed) or (length != 8 and tag(nxt) != tag(seed)):
            raise AssertionError("wrong register operation")
        value, seed = rotate(length, value), nxt
    return engine, reports


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--length", type=int, choices=SIZES, default=8)
    parser.add_argument("--value", type=int, default=37)
    parser.add_argument("--seed", type=int, default=3)
    parser.add_argument("--width", type=int, default=64)
    parser.add_argument("--beats", type=int, default=16)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--all", action="store_true", help="replay all 336 programs on eight seeds")
    args = parser.parse_args()
    verify()
    if args.all:
        for k, count in SIZES.items():
            for p in range(count):
                for s in range(8):
                    engine, _ = replay(k, p, s, args.width, args.beats, backend=args.backend)
            print(engine, k, count, "programs")
    else:
        name, run = replay(args.length, args.value, args.seed, args.width, args.beats,
                           backend=args.backend)
        print(name)
        for item in run:
            print(item)
