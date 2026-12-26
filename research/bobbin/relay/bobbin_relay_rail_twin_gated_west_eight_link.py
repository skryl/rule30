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


def triple_body(u, v, e):
    """Variable sites 9, 13, 15, 18, 28, 29 in the wider packet."""
    return 0x4D5DF09 ^ (u * 0x5100) ^ (v << 17) ^ (e * 0x18000000)


def triple_row(d, u, v, e, word):
    return west_row(duration(d)-1, triple_body(u, v, e), 29, word)


def check_triple(d, u, v, e, word, backend):
    n = duration(d)-1
    row = triple_row(d, u, v, e, word)
    turns = [(8*t, -t-9, 17) for t in range(n-1, n+4)]
    next_tick = (8*(n+3)+1, -n-4, 1)
    engine, observations = sample(row, turns+[next_tick], backend)
    codes = tuple(int(s[:9][::-1], 2) for s in observations[:4])
    if codes != tuple(map(command.token, packet(u, v, 1))):
        raise ArithmeticError(("NAND commands", codes))
    x, y, r = (int(s[9:][::-1], 2) for s in observations[2:-1])
    if (x & 1, y & 1, y >> 3 & 1, r & 1) != (u, v, 1-u, 1-(u & v)):
        raise ArithmeticError(("NAND", x, y, r))
    trio = observations[-2][7:10]
    result = int(observations[-1])
    if trio != f"1{1-e}{1-(u & v)}" or result != (u & v & e):
        raise ArithmeticError(("last step", trio, result))
    return engine, (x, y, r), trio, result


def previous(a, b, last, ticks):
    """Temporal edge running east at unit speed, reconstructed from its neighbors."""
    x = a | b
    shift = 1
    while shift < ticks:
        x ^= x >> shift
        shift *= 2
    return x ^ (last * ((1 << ticks)-1))


def continuation(d, u, v, e, word, code, backend):
    """Prepare only the extra western cells in the requested observation cone."""
    from research.general.orbits.orbits import rays
    n = duration(d)-1
    ticks = 8*(n+3)+1
    site = -n-4
    original = triple_row(d, u, v, e, word)
    if not code:
        raise ValueError("empty continuation")
    traces = []
    for j in (0, 1):
        engine, dates = rays(original, '1', ticks-1, backend, site=original.start+j)
        bits = bytearray(b'0')*ticks
        for t in dates:
            bits[t] = 49
        traces.append(int(bits[::-1], 2))
    a, b = traces
    target = command.profile(code)
    target += command.baseline(9*len(code))[len(target):]
    extension = []
    for x in target[:9*len(code)]:
        a, b = previous(a, b, int(x), ticks), a
        extension.append(str(a & 1))
    if len(extension) != 9*len(code):
        raise ArithmeticError("missing controller cells")
    start = original.start-len(extension)
    row = Row(''.join(extension[::-1])+original.data, start)
    windows = [(ticks+8*k, site-k-9, 17) for k in range(len(code)+1)]
    name, samples = sample(row, windows, backend)
    for i, op in enumerate(code):
        raw = int(samples[i][:9][::-1], 2)
        register = int(samples[i][9:][::-1], 2)
        if raw != command.token(op) or command.transfer(op, register) & 1 != int(samples[i+1][9]):
            raise ArithmeticError(("continuation", i, raw, register))
    trace = ''.join(s[9] for s in samples)
    if engine != name or int(trace[0]) != (u & v & e):
        raise ArithmeticError(("starting signal", engine, name, trace))
    if code[0] in (6, 7) and int(trace[1]) != ((u & v & e) ^ (7-code[0])):
        raise ArithmeticError(("post-product transfer", code, trace))
    return name, trace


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

        for u, v, e in product(range(2), repeat=3):
            name, observed, trio, answer = check_triple(args.index, u, v, e, 129, args.backend)
            print(name, "gap", n-1, "tick", 8*(n+2)+1, "input", u, v, e,
                  "bytes", observed, "last step", trio, answer, flush=True)

        for e, op in ((1, 6), (0, 7)):
            name, trace = continuation(args.index, 1, 1, e, 129, (op, 3, 4, 6, 6, 3, 5), args.backend)
            print(name, "continuation", e, op, trace, flush=True)


if __name__ == "__main__":
    main()
