"""Replay the one-bit switch and dual accumulator on exact moving windows."""

from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import suffix
from research.general.rule30.rule30 import Row


def digits(value, width):
    return format(value, f"0{width}b")[::-1]


def drive(op, a, b, c):
    return (0x14F00 + 64*(1-op) + 8*a + 4*b +
            2*((a & b) if op else (a | b)) +
            (c ^ (((1-a) & b) if op else a)))


def dual(a, b, c, d):
    return (0x3BCFCC0 + 32*a + 16*(1-b) + 8*(a & b) +
            4*(a & (1-b)) + 2*c + 1-d)


def path(frames, start):
    """Cross sites until the handoff from -1 to -2, testing all CNOTs."""
    tick = 0
    taps = {}
    for i in range(start, -2, -1):
        # Site -3 is at string index zero.
        j = i+3
        t = tick
        source = int(frames[t][j])
        while frames[tick][j+1] == "1":
            tick += 1
        tick += 1
        if int(frames[tick][j-1]) != source ^ int(frames[t][j-1]):
            raise AssertionError("guarded transfer")
        taps[i] = (t, source, tick)
    return taps


def check_drive(backend, rounds):
    for op, a, b, c in product(range(2), repeat=4):
        row = Row("000"+digits(drive(op, a, b, c), 17), start=-3)
        engine, frames = suffix(row, [(t, t-3, 20) for t in range(32*rounds+1)], backend)
        for m in range(rounds):
            view = frames[32*m:32*m+33]
            taps = path(view, 14)
            if tuple(taps[i][1] for i in (3, 2, 0)) != (a, b, c):
                raise AssertionError("switch operands")
            a, b, c = 1-a, b ^ a, c ^ (int(a == op) & (1-b))
            t, _, u = taps[-1]
            if (u == t+1) != bool(c) or u >= 32:
                raise AssertionError("switch decision")
            if view[32][3:] != digits(drive(op, a, b, c), 17):
                raise AssertionError("switch return")
    return engine


def check_dual(backend, rounds):
    # Infer the command from all four independently loaded data words.
    outputs = {}
    for a, b, c, d, e, f, g in product(range(2), repeat=7):
        row = Row(f"{g}{f}{e}"+digits(dual(a, b, c, d), 26), start=-3)
        windows = [(128*m+t, 128*m+t-3, 29) for m in range(rounds) for t in range(53)]
        engine, frames = suffix(row, windows+[(128*rounds, 128*rounds-3, 29)], backend)
        for m in range(rounds):
            view = frames[53*m:53*m+54]
            taps = path(view, 17)
            if tuple(taps[i][1] for i in (5, 4, 1, 0)) != (a, b, c, d):
                raise AssertionError("dual operands")
            t, _, u = taps[0]
            carry = c ^ ((1-a) & (1-b))
            if t != 24+a+2*(1-b) or (u == t+1) != bool(carry):
                raise AssertionError("dual decision")
            if view[51][3:5] != f"{d^(1-carry)}{1-carry}":
                raise AssertionError("fixed-time read")
            if int(view[52][2]) != int(view[51][2]) ^ (d | (1-carry)):
                raise AssertionError("western gate")
            g1, f1, e1 = map(int, view[-1][:3])
            state = (a, b, c, d, e)
            result = (e1 ^ e, f1 ^ f, g1 ^ g)
            if outputs.setdefault(state, {}).setdefault(f, result) != result:
                raise AssertionError("dependence on g or round")
            a, b, c, d = 1-a, b ^ a, carry, d ^ (1-carry)
            e, f, g = e1, f1, g1
            if view[-1][3:] != digits(dual(a, b, c, d), 26):
                raise AssertionError("dual return")
    commands = set()
    for table in outputs.values():
        u, v, z = table[0]
        if table[1][:2] != (u, v):
            raise AssertionError("feedback from operand to controller")
        commands.add((u, v, z ^ table[1][2], z))
    if len(commands) != 16:
        raise AssertionError("missing command")
    return engine, len(commands)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--rounds", type=int, default=16)
    args = parser.parse_args()
    if args.rounds <= 0:
        parser.error("rounds must be positive")
    engine = check_drive(args.backend, args.rounds)
    print(engine, "switch", 16, "rows", args.rounds, "rounds")
    engine, size = check_dual(args.backend, args.rounds)
    print(engine, "dual", 128, "rows", args.rounds, "rounds", size, "joint commands")


if __name__ == "__main__":
    main()
