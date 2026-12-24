"""One cyclic tag step through the unary division and command bank.

The compact physical replay uses a one-symbol input and small programs.
The fixed universal eight-rule appendants are covered symbolically in
Lean. Their enormous unary patches are never materialized here.
"""

from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_divide import front_at
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_divide_table import (
    observe as read, run,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_choice import launch


def number(word):
    """Low to high in tape order. The terminal one records all trailing zeros."""
    if set(word) - {"0", "1"}:
        raise ValueError("expected a binary tape")
    return int("1"+word[::-1], 2)


def tables(rules, tail_length):
    if not rules or tail_length < 0:
        raise ValueError("empty rule table or negative length")
    size = len(rules)
    add = (0,)*size + tuple((number(s)-1) << tail_length for s in rules)
    rotate = tuple((r+1) % size for r in range(size))*2
    return add, rotate


@lru_cache(maxsize=8)
def compact(rules, phase, head):
    """No prediction of the phase output, appended word or halt result."""
    m = len(rules)
    if not 0 <= phase < m or head not in (0, 1):
        raise ValueError("invalid phase or head")
    add, rotate = tables(rules, 0)
    initial = launch(0, 1-head, m, 0, 19*m+11+phase)
    return run(initial, 151*m+635+phase, 4*m, add, rotate, m-1)


def halt_cell(bias, size):
    return front_at(bias, size, 0, 1)


def observe(row, bias, rules, *, backend="auto"):
    upper = max(map(number, rules))
    return read(row, bias, len(rules)-1, upper, backend=backend)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("head", type=int, choices=(0, 1))
    args = parser.parse_args()
    rules = ("1",)
    row, bias = compact(rules, 0, args.head)
    print(len(row.data), halt_cell(bias, len(rules)), observe(row, bias, rules))


if __name__ == "__main__":
    main()
