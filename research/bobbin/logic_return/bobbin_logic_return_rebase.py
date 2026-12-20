"""Replay the low-0/1 valuation-parity program on the five binary appendants."""
from argparse import ArgumentParser
from gc import collect
from typing import NamedTuple

from .bobbin_logic_return_race import read
from .bobbin_logic_return_tail_resonance_quotient import (
    DROP, DURATION, HISTORY, Quotient, State,
)


class Report(NamedTuple):
    bits: int
    digits: str
    sweeps: int
    commands: int
    state: State


def program(depth):
    """Compile a controller independently of the initial number of blocks."""
    if depth < 1:
        raise ValueError("positive program depth required")
    c = Quotient()
    scale = even = odd = c.text("0")
    yes = c.finish(1, State(0, ()))
    no = c.finish(1, State(0, (0,)))
    for j in range(depth):
        scale = c.site(0, (c.link(6, 0, 0, scale, 0), c.link(1, 0, 0, even, 1)))
        if j+1 < depth:
            even, odd = (c.site(0, (c.link(1, 0, 0, odd, 0), yes)),
                         c.site(0, (c.link(1, 0, 0, even, 0), no)))
    return c, scale


def install(depth, population):
    if population < 0:
        raise ValueError("negative population")
    c, node = program(depth)
    return c.entry(0, node, population)


def replay(depth, population):
    """Observe the actual cursor for sweep dates. Never edit an evolving row."""
    raw, root = install(depth, population)
    # Release the compiler's recursive memo tables before the first long sweep.
    collect()
    bits = raw.length[root]
    commands = sweeps = 0
    digits = []
    stripping = False

    def advance(k):
        nonlocal raw, root, commands, sweeps
        for _ in range(k):
            size = raw.length[root]
            raw, root = raw.sweep(root, commands % 5)
            commands += size
            sweeps += 1

    advance(1)
    for _ in range(depth):
        # Rebase.Parity.signal gives 4 + the current population mod 5.
        bit = (commands + raw.length[root] + 1) % 5
        if bit > 1:
            raise ValueError("the generated register left the 0/1 promise")
        digits.append(str(bit))
        if stripping and bit:
            advance(DURATION[1]+len(DROP))
            return Report(bits, "".join(digits), sweeps, commands, read(raw, root, commands))
        coefficient = 1 if stripping or bit else 6
        advance(DURATION[bit]+len(HISTORY[coefficient-1]))
        stripping = stripping or bool(bit)
    raise ValueError("supplied depth reached before the terminal arm")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int)
    parser.add_argument("population", type=int, help="number of 300000 units")
    args = parser.parse_args()
    print(replay(args.depth, args.population))


if __name__ == "__main__":
    main()
