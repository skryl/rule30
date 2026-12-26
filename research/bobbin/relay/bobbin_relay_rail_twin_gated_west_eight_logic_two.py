"""Two-bit carry out on a fixed autonomous orbit, including incoming carry."""

import argparse
from itertools import product

from . import bobbin_relay_rail_twin_gated_west_eight_logic_serial as serial


SITES = ((2,), (21,), (28,), (45, 51, 56, 74), (52, 53, 57))
BASE = 1219172207560978


def word(x, u, v, g, h, tail=0):
    parts = zip((x, u, v, g, h), SITES)
    return BASE + (tail << 512) + sum(bit << i for bit, sites in parts for i in sites)


def run(x, u, v, g, h, tail=0, backend="auto"):
    name, regs, inputs = serial.run(word(x, u, v, g, h, tail), 5, backend)
    total = (1-x)+u+v
    carry = total//2
    middle = int(total == 2) & (g | h)
    if g:
        last = (1-h) & ((1-carry) | ((1-x) & u & (1-v)))
    else:
        last = (1-h) | (1-carry) | ((1-x) & (1-u) & v)
    if inputs[:4] != [u | v, 1-(u & v), middle, last]:
        raise ArithmeticError("generated disjunctions")
    overflow = ((1-x)+(u+2*g)+(v+2*h))//4
    if regs[:5] != [x, (1-x) & (u | v), 1-carry, middle, 1-overflow]:
        raise ArithmeticError("registers")
    return name, regs, inputs


def report(backend):
    for data in product(range(2), repeat=5):
        name, regs, inputs = run(*data, tail=37, backend=backend)
        print(name, data, "operands", inputs[:4], "carries", 1-regs[2], 1-regs[4])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("avx512", "avx2", "auto", "python"),
                        default="auto")
    report(parser.parse_args().backend)
