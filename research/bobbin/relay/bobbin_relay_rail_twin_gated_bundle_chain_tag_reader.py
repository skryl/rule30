"""A second cyclic tag command from the first written tape.

The one-symbol compact loader is practical for small rules. No computed
head, new length or command is passed back into the row. The native replay
requests a batch of forward windows and decodes only after propagation.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_divide_table import (
    commands, install,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_tag import number, tables
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_choice import START, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def invert(word):
    return word.translate(str.maketrans("01", "10"))


def code(word):
    return number(invert(word))


def bank(rules, tail_length):
    add, rotate = tables(tuple(map(invert, rules)), tail_length)
    return add, tuple(code(rules[i])-1 for i in rotate)


@lru_cache(maxsize=6)
def compact(rules, phase, head):
    m = len(rules)
    if not 0 <= phase < m or head not in (0, 1):
        raise ValueError("invalid phase or head")
    program = [2*m-1]*(4*m) + commands(*bank(rules, 0))
    row, bias = install(launch(0, 1-head, m, 0, 19*m+11+phase), 151*m+635+phase, program)
    bias += 2
    plate = "110" if (bias+19) % 2 else "010"
    return Row(plate+row.data[START:], -2), bias


def bit(bias, r):
    t = 313+15*bias+15*r
    return t, t+1, 1


def packet(bias, r):
    t = 321+15*bias+30*r
    return t, t-2, 3


def stop2(front1, front2, front3, fire1):
    return not front1 or (not (front2 and front3) and not fire1)


class Report(NamedTuple):
    tape: int
    command_packet: int | None
    halt_by_two: bool


def observe(row, bias, rules, *, backend="auto"):
    upper = max(3, max(map(code, rules)))
    requests = sorted([bit(bias, r) for r in range(1, upper+1)] +
                      [packet(bias, r) for r in range(upper//2+1)])
    engine, data = sample(row, requests, backend)
    cells = {key: int(word, 2) for key, word in zip(requests, data)}
    front = [cells[bit(bias, r)] for r in range(1, upper+1)]
    tape = 1+front.index(0)
    halt = stop2(*front[:3], cells[packet(bias, 1)] >> 2)
    if tape == 1:
        return engine, Report(tape, None, halt)
    q = tape//2
    if any(cells[packet(bias, r)] != 3 for r in range(q)):
        raise ValueError("early command")
    return engine, Report(tape, cells[packet(bias, q)], halt)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("head", type=int, choices=(0, 1))
    parser.add_argument("rules", nargs="+")
    args = parser.parse_args()
    row, bias = compact(tuple(args.rules), 0, args.head)
    print(len(row.data), bias, observe(row, bias, args.rules))


if __name__ == "__main__":
    main()
