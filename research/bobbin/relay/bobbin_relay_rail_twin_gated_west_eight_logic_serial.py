"""Physical arithmetic after the WestEight load pair 36.

Every replay checks the entire growing eastern register against a raw
Rule 30 run. A register comes from the previous gate. The operations
always use the same cycle, across all operands and continuations.
"""

import argparse
from itertools import product

from . import bobbin_relay_rail_twin_gated_west_eight_logic_latch as latch


def short_word(u, v, f, tail=0):
    return 5197710937819394 + 4*u + 16*v + (f << 23) + (tail << 600)


def ripple_word(x, u, v, g, tail=0):
    return (592754626791698 + 4*x + (u << 25) + (v << 26) + (385*g << 39)
            + (tail << 300))


def run(word, visits, backend="auto"):
    name, words = latch.logic.replay(latch.LOAD, word, 2+16*visits, backend)
    gates = latch.triples(words, 2)
    regs = [x for x, _, _ in gates] + [latch.bit(words[-1], 3)]
    inputs = [a | b for _, a, b in gates]
    return name, regs, inputs


def short(u, v, f, tail=0, backend="auto"):
    name, regs, inputs = run(short_word(u, v, f, tail), 6, backend)
    product_bit = u & v
    intermediate = f & (u ^ v)
    carry = product_bit | intermediate
    empty = int(not (u | v | f))
    low = u ^ v ^ f
    if inputs[:5] != [f & (u | v), 1-product_bit, carry, empty, low]:
        raise ArithmeticError("short adder signals")
    if regs[:6] != [product_bit, intermediate, 1-carry, carry, empty, low]:
        raise ArithmeticError("short adder trajectory")
    if regs[5] + 2*regs[3] != u+v+f:
        raise ArithmeticError("sum and carry")
    return name, regs, inputs


def ripple(x, u, v, g, tail=0, backend="auto"):
    name, regs, inputs = run(ripple_word(x, u, v, g, tail), 4, backend)
    if inputs[:3] != [u | v, 1-(u & v), g]:
        raise ArithmeticError("OR, NAND, independent digit")
    carry = ((1-x)+u+v)//2
    if regs[:4] != [x, (1-x) & (u | v), 1-carry, carry & g]:
        raise ArithmeticError("incoming carry and further selection")
    return name, regs, inputs


def account(regs, inputs):
    """Pair endogenous disjunctions. The low bits are algebraic readings."""
    left = right = low = 0
    for i in range(len(inputs)//2):
        carry = 1-regs[2*i]
        b = 1-inputs[2*i+1]
        a = inputs[2*i] | b
        low += (a ^ b ^ carry) << i
        left += a << i
        right += b << i
        if low + ((1-regs[2*i+2]) << (i+1)) != left + right + 1-regs[0]:
            raise ArithmeticError(("prefix", i))
    return low


def report(backend):
    for fn, size in ((short, 3), (ripple, 4)):
        for data in product(range(2), repeat=size):
            name, regs, inputs = fn(*data, tail=37, backend=backend)
            account(regs, inputs)
            print(name, fn.__name__, data, "registers", regs, "operands", inputs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("avx512", "avx2", "auto", "python"),
                        default="auto")
    report(parser.parse_args().backend)
