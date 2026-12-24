"""Feed the first tag result into a programmed periodic Rule 30 row.

The compact physical example has one one-bit appendant and one input
bit. All samples are taken in one forward propagation. The general bank
arithmetic also covers arbitrary nonempty cyclic tag configurations.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_divide_table import (
    commands, install,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_flow import block
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag import number, tables
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_choice import START, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class Scheme(NamedTuple):
    slots: tuple[int, ...]
    size: int
    scale: int
    bound: int
    gains: tuple[int, ...]


def scheme(rules, length):
    gain, rotate = tables(rules, length)
    m = len(rules)
    d = 2*m
    slots = []
    for s in range(2*d):
        c, z = divmod(s, d)
        suffix = max(length + (len(rules[z % m]) if z >= m else 0)-1, 0)
        payment = (number(rules[rotate[z]])-1) << suffix if c else 0
        slots.append(2*payment+1-c)
    size = max(slots)+1
    scale = d*size+1
    return Scheme(tuple(slots), size, scale, d*scale*(2 << length),
                  tuple(scale*g+size*z for z, g in enumerate(gain)))


def film(scheme):
    size = scheme.size
    zero = block(0, False)
    skip = block(0, True)*size
    punch = block(size, False)
    return "".join((zero*(size-w-1) + skip + punch + zero*w)[::-1] for w in scheme.slots)


def gate(bias, size, d, k):
    t = 15*bias+30870*size*k+15*(k//d)
    return t, t+408-45279*size*k, 1


def marker(bias, size, d, k, a):
    m = k + 2*d*(k//d)
    t = 15*bias+30840*size*m+15990*size+15*(size*k+size*m+2*(a+1))
    return t, t+408-45279*size*m-23483*size, 1


@lru_cache(maxsize=4)
def compact(appendant, head):
    if appendant not in ("0", "1") or head not in (0, 1):
        raise ValueError("expected one bit for each input")
    spec = scheme((appendant,), 0)
    size = spec.size
    initial = launch(0, 1-head, 1, 0, 30-4*size)
    table = [1]*spec.bound + commands(spec.gains, (0, 0))
    full, bias = install(initial, 786-4*size, table)
    prefix = full.data[START+407:]
    mask = (1 << len(prefix))-1
    x = int(prefix, 2)
    for _ in range(28):
        x = (x ^ (x << 1 | x << 2)) & mask
    return Row(f"{x:0{len(prefix)}b}", 408, film(spec)), bias+2, size


class Reading(NamedTuple):
    first_low: int
    gate_time: int
    second_code: int | None
    final_time: int


def observe(row, bias, size, *, backend="auto"):
    # One rule, one initial symbol and at most one new symbol per step.
    gates = [gate(bias, size, 2, k) for k in range(8)]
    words = [[marker(bias, size, 2, k, a) for a in range(4)] for k in range(4, 8)]
    windows = sorted(gates+[p for line in words for p in line])
    engine, data = sample(row, windows, backend)
    cells = dict(zip(windows, data))
    k = next(k for k, p in enumerate(gates) if cells[p] == "0")
    if k < 4:
        return engine, Reading(k, gates[k][0], None, gates[k][0])
    line = words[k-4]
    a = next(a for a, p in enumerate(line) if cells[p] == "0")
    return engine, Reading(k, gates[k][0], a, line[a][0])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("appendant", choices=("0", "1"))
    parser.add_argument("head", type=int, choices=(0, 1))
    args = parser.parse_args()
    row, bias, size = compact(args.appendant, args.head)
    print(len(row.data), len(row.left), bias, size, flush=True)
    print(observe(row, bias, size))


if __name__ == "__main__":
    main()
