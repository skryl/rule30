"""Three remote positive operands and an autonomous serial full adder.

Sample the three input pins, the first result and the restored register
on the same unmodified Rule 30 orbit. The controller is fixed. Only the
three designated initial cells vary. The large return dates proved in
Lean are not used to obtain any finite addition below.
"""

import argparse
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from . import bobbin_relay_rail_twin_gated_west_eight_logic_latch as latch


BASE = 805041854
SITES = (1079, 1084, 2218)


def launch(d, e, f):
    return BASE + (d << SITES[0]) + (e << SITES[1]) + (f << SITES[2])


def trace(word, count, backend="auto"):
    """Read each gate directly, restricting only the initial observation cone."""
    west = latch.logic.prefix(latch.CYCLE, 144*count + 17)[0]
    row = Row(west[::-1] + bin(word)[2:][::-1], -len(west))
    windows = []
    for k in range(count):
        t, u = 128*k, -16*k
        windows.extend(((t, u, 17), (t+48, u-6, 12), (t+64, u-3, 1)))
    windows.append((128*count, -16*count, 17))
    name, samples = sample(row, windows, backend)
    _, lit, dim = latch.register()
    out = []
    for k in range(count):
        before, pins, early, after = samples[3*k:3*k+4]
        x, a, b = (int(pins[i]) for i in (0, 8, 11))
        y = (1-x) & (a | b)
        if int(before[::-1], 2) not in (lit if x else dim):
            raise ArithmeticError(("contact", k, before, pins))
        if int(early) != y or int(after[::-1], 2) not in (lit if y else dim):
            raise ArithmeticError(("result and return", k, early, after))
        out.append((x, a, b))
    return name, out


def adder(d, e, f, backend="auto"):
    name, gates = trace(launch(d, e, f), 245, backend)
    x = [gate[0] for gate in gates]
    if (x[47], x[48], x[49], x[52]) != (1-d, d & (1-e), d & e, d ^ e):
        raise ArithmeticError("early half adder")
    if gates[141] != (1-(d & e), d & e & (1-f), d & (1-e) & f):
        raise ArithmeticError("branch")
    if x[142] != (d & e & (1-f)) or x[187] != (d & e & f):
        raise ArithmeticError("masked products")
    if x[212] + 2*x[244] != d + e + f:
        raise ArithmeticError("sum and carry")
    return name, gates


def report(backend):
    for d, e, f in product(range(2), repeat=3):
        name, gates = adder(d, e, f, backend)
        print(name, (d, e, f), "visit 141", gates[141], "products",
              (gates[142][0], gates[187][0]), "sum", gates[212][0],
              "carry", gates[244][0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", choices=("avx512", "avx2", "auto", "python"),
                        default="auto")
    report(parser.parse_args().backend)
