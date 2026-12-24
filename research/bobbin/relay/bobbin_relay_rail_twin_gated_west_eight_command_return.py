"""A distant half adder and a second operation on its changed carry."""

import argparse
from functools import cache
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

from . import bobbin_relay_rail_twin_gated_west_eight_command as cmd


def program(u, z):
    return (4+u,)+(4,)*712+(5, 8+z)


@cache
def load(u, z):
    return cmd.launch(program(u, z), 0)


def initial(u, v, z):
    blank = load(u, z)
    return Row(blank.data[:-1]+bin(v << 1024)[2:][::-1], blank.start, blank.left)


def expected(u, v, z):
    carry = u & v
    s = u ^ v
    d = (1-u) & v
    return (
        (1, 1-v, 1-u, 1-v, 1-v, 1-u, 1-u),
        (carry, d, s, d, s),
        (carry ^ z, 1-carry, 0, 1-v, 1-u, u & (1-v)),
        (u ^ z) & v,
    )


def local(u, v, z):
    word = v << 1024
    ops = program(u, z)
    for op in ops[:-1]:
        word = cmd.transfer(op, word)
    cone = ((word & 65535) << 9) | cmd.token(ops[-1])
    after = [cone]
    for _ in range(8):
        cone ^= (cone >> 1) | (cone >> 2)
        after.append(cone)
    return word & 65535, after


def relay():
    for z, data in product(range(2), range(8)):
        w = (21-z)+(data << 8)
        for _ in range(5):
            w ^= (w >> 1) | (w >> 2)
        if w & 1 != ((data & 1) ^ z):
            raise ArithmeticError("invalid relay")


def replay(u, v, z, backend="auto", later=64):
    x = initial(u, v, z)
    pins, adder, out, second = expected(u, v, z)
    number, cone = local(u, v, z)
    requests = [
        (8, -1, 1), (5712, -714, 16), (5714, -713, 7),
        (5715, -720, 13), (5720, -715, 6), (5728, -716, 1),
    ]
    requests.extend((5720+8*j, -785-j, 76) for j in range(later+1))
    requests.sort()
    engine, raw = sample(x, requests, backend)
    data = dict(zip(requests, raw))
    def require(t, start, cells):
        values = tuple(int(c) for c in data[t, start, len(cells)])
        if values != cells:
            raise ArithmeticError((u, v, z, t, start, values, cells))
    require(8, -1, (u,))
    require(5712, -714, tuple((number >> i) & 1 for i in range(16)))
    require(5714, -713, pins)
    require(5715, -720, tuple(((21-z) >> i) & 1 for i in range(8))+adder)
    require(5720, -715, out)
    require(5728, -716, (second,))
    prev = None
    for j in range(later+1):
        tile = data[5720+8*j, -785-j, 76]
        mask = int(tile[70:][::-1], 2)
        if tile[:70] != cmd.west.PROFILE[::-1]:
            raise ArithmeticError(("west", j))
        if prev is not None and cmd.west.gate(prev) != mask & 1:
            raise ArithmeticError(("gate", j))
        prev = mask
    if (cone[8] & 63) != sum(a << i for i, a in enumerate(out)):
        raise ArithmeticError("cone")
    return engine, -x.start, number, data[5715, -720, 13][8:], data[5720, -715, 6], second


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--later", type=int, default=64)
    args = cli.parse_args()
    if args.later < 0:
        cli.error("negative turn count")
    relay()
    print("u v z engine west input16 half-adder release second")
    for bits in product(range(2), repeat=3):
        print(*bits, *replay(*bits, args.backend, args.later), flush=True)


if __name__ == "__main__":
    main()
