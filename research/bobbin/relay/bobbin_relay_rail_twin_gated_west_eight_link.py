"""Literal operands in a western period-67 background on one Rule 30 orbit."""

import argparse
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from . import bobbin_relay_rail_twin_gated_west_eight_command as command
from .bobbin_relay_rail_twin_gated_west_eight_logic import image


STOCK = "1101010101101001010111000110111001101011001011101111010101111000010"
PERIOD = 137216
PLAIN = 0x25AA59
RIGHT = 0x220000


def packet(u, v, z):
    return 8, u, 2+v, 4+z


def masks():
    """Allow every assignment to the seven fresh eastern bits at each step."""
    a = image(range(256), 8)
    yield a
    for u in range(2):
        b = image(a, u)
        yield b
        if any(x & 1 != u for x in b):
            raise ArithmeticError("first operand")
        for v in range(2):
            c = image(b, 2+v)
            yield c
            for x, z in product(c, range(2)):
                if ((x & 1, x >> 3 & 1) != (v, 1-u) or
                        command.transfer(4+z, x) & 1 != (u & v) ^ z):
                    raise ArithmeticError(("contact", u, v, z, x))


def body(u, v, z):
    """Low bit first in order from the nearest site to the farthest west."""
    return PLAIN ^ (u << 8) ^ (v * RIGHT) ^ (z << 26)


def duration(d):
    if d < 0:
        raise ValueError("negative spacing index")
    return PERIOD*(d+1)-1


def west_row(n, bits, size, word):
    if word < 0 or n < 0:
        raise ValueError("negative data or length")
    near = (STOCK * (9*n//67+1))[:9*n]
    width = 9*n+size
    left = STOCK[width % 67:] + STOCK[:width % 67]
    return Row(format(bits, f"0{size}b")+near[::-1]+bin(word)[2:][::-1], -width, left)


def launch(d, u, v, z, word):
    return west_row(duration(d), body(u, v, z), 27, word)


def long_seed(u, v, word):
    """Small n=2 instance of the separate 72-site alignment."""
    bits = 0x62041CAF91407B7B68 ^ (u * 0x6C89E0000000000000) ^ (v * 0x924000000000000000)
    return west_row(2, bits, 72, word)


def cycle():
    """Reproduce the 32 groups of eight lanes in LinkShortCycle."""
    # Each eight-bit digit contains one bit from every assignment.
    words = [body(u, v, z) for z, v, u in product(range(2), repeat=3)]
    x = sum(((w >> (26-i)) & 1) << (8*i+j)
            for j, w in enumerate(words) for i in range(27))
    initial = x
    east = [sum(255 << (8*i+216) for i in range(16)
                if STOCK[(9*k-1-i) % 67] == '1') for k in range(66, -1, -1)]
    mask = (1 << 216)-1
    rows = []
    for k in range(2048):
        if k % 64 == 0:
            rows.append(x)
        for w in east:
            x |= w
            for _ in range(8):
                x ^= (x >> 8) | (x >> 16)
            x &= mask
    if x != initial:
        raise ArithmeticError("missing return")
    return rows


def check(row, n, u, v, z, backend):
    """Check all four commands, including the physical inputs of the final gate."""
    engine, inputs = sample(row, [(8*t, -t-9, 17) for t in range(n-1, n+4)], backend)
    codes = tuple(int(s[:9][::-1], 2) for s in inputs[:4])
    if codes != tuple(map(command.token, packet(u, v, z))):
        raise ArithmeticError(("commands", codes))
    x, y, r = (int(s[9:][::-1], 2) for s in inputs[2:])
    pins = (x & 1, y & 1, y >> 3 & 1, r & 1)
    if pins != (u, v, 1-u, (u & v) ^ z):
        raise ArithmeticError(("logic", pins))
    return engine, (x, y, r)


def series(count, word, backend):
    """Repeated packets in the original command encoder, with other operations between."""
    seq = []
    dates = []
    for k in range(count):
        seq.extend((3, 4, 6, 6, 3, 5)[:k % 7])
        u, v, z = (k & 1, k >> 1 & 1, k >> 2 & 1)
        dates.append((len(seq), u, v, z))
        seq.extend(packet(u, v, z))
    engine, w = command.replay(tuple(seq), word, 12, backend)
    for i, u, v, z in dates:
        if ((w[i+2] & 1, w[i+3] & 1, w[i+3] >> 3 & 1, w[i+4] & 1)
                != (u, v, 1-u, (u & v) ^ z)):
            raise ArithmeticError(("packet", i))
    return engine, len(seq), w[-1].bit_length()


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--deep", action="store_true")
    cli.add_argument("--index", type=int, default=0)
    args = cli.parse_args()
    print("masks", list(map(len, masks())), "chunks", len(cycle()))
    print("series", series(32, 313, args.backend), flush=True)
    for u, v in product(range(2), repeat=2):
        print("72 sites", u, v, check(long_seed(u, v, 129), 7, u, v, 0, args.backend))
    if args.deep:
        if args.backend == "python":
            cli.error("the long replay needs a native backend")
        n = duration(args.index)
        for u, v, z in product(range(2), repeat=3):
            e, observed = check(launch(args.index, u, v, z, 129), n, u, v, z, args.backend)
            print(e, "gap", n, "tick", 8*(n+3), "input", u, v, z, "bytes", observed, flush=True)


if __name__ == "__main__":
    main()
