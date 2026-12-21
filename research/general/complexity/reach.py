"""Directed reachability from unsigned edge pins on one physical orbit.

A command lookup visits one path in the repeated-squaring formula. It
knows the number of vertices and endpoints, never the graph's edges.
The explicit row is quasipolynomial in the number of vertices.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.complexity import uniform as u


@dataclass(frozen=True)
class Routing:
    bits: int
    rounds: int
    source: int
    target: int

    def __post_init__(self):
        if self.bits < 0 or self.rounds < 0:
            raise ValueError("expected nonnegative dimensions")
        if not all(0 <= v < 1 << self.bits for v in (self.source, self.target)):
            raise ValueError("endpoint outside the graph")

    @property
    def depth(self):
        return (self.bits+1)*self.rounds

    @property
    def ticks(self):
        return u.ticks(self.depth)

    def walk(self, route):
        """Name one edge and a final mode. A diagonal is constant true."""
        if not 0 <= route < 4**self.depth:
            raise IndexError(route)
        mode = u.ROOT
        table = u.modes()
        a, b = self.source, self.target
        shift = 2*self.depth
        for _ in range(self.rounds):
            mid = 0
            for _ in range(self.bits):
                # OR takes NAND of complementary subtrees.
                shift -= 2
                digit = (route >> shift) & 3
                mode = table[table[mode][2][digit]][3]
                mid = 2*mid+(digit & 1)
            # AND complements the result of NAND.
            shift -= 2
            digit = (route >> shift) & 3
            mode = table[table[mode][3]][2][digit]
            if digit & 1:
                a = mid
            else:
                b = mid
        return (1 if a == b else (a, b)), mode

    def command(self, i):
        route, offset = divmod(i, u.BLOCK)
        pin, mode = self.walk(route)
        digit = u.words()[u.modes()[mode][:2]][offset]
        return pin if digit == "X" else int(digit)

    def wire(self, j):
        """Position j from the west end of the centered light cone."""
        if not 0 <= j <= 2*self.ticks:
            raise IndexError(j)
        k = u.finger.WIDTH*u.amount(self.depth)-1-j
        if k < 0:
            return int(u.finger.START[36+k]) if k >= -36 else 0
        index, slot = divmod(k, u.finger.WIDTH)
        if slot == u.finger.PIN:
            return self.command(index)
        return int(u.finger.BLOCKS[0][slot])

    def pins(self):
        """Stream each group of 18 commands without materializing the tree."""
        table, words = u.modes(), u.words()
        for route in range(4**self.depth):
            pin, mode = self.walk(route)
            for digit in words[table[mode][:2]]:
                yield pin if digit == "X" else int(digit)

    def commands(self, edges):
        return "".join(str(int(pin in edges) if isinstance(pin, tuple) else pin)
                       for pin in self.pins())

    def evaluate(self, edges):
        """Simulate the certified five-state instruction semantics."""
        state = 2
        for pin in self.pins():
            bit = int(pin in edges) if isinstance(pin, tuple) else pin
            state = u.UPDATE[bit][state]
        return state == 2

    def physical(self, edges, backend="auto"):
        return u.run(self.commands(edges), backend)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("bits", type=int, help="log base 2 of the vertex count")
    p.add_argument("source", type=int)
    p.add_argument("target", type=int)
    p.add_argument("edges", nargs="*", help="edge pairs as a,b")
    p.add_argument("--rounds", type=int, help="limit paths to 2^rounds edges")
    p.add_argument("--lookup", type=int, help="show only this initial cell")
    p.add_argument("--physical", action="store_true", help="run every Rule 30 tick")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    rounds = args.bits if args.rounds is None else args.rounds
    layout = Routing(args.bits, rounds, args.source, args.target)
    edges = {tuple(map(int, e.split(","))) for e in args.edges}
    if any(len(e) != 2 or any(v < 0 or v >= 1 << args.bits for v in e) for e in edges):
        p.error("use valid endpoint pairs a,b")
    print("vertices", 1 << args.bits, "commands", u.amount(layout.depth),
          "cells", 2*layout.ticks+1, "ticks", layout.ticks, flush=True)
    if args.lookup is not None:
        print("initial cell", args.lookup, "reads", layout.wire(args.lookup))
    elif args.physical:
        if layout.ticks > 10000000:
            p.error("use physical simulation for small examples up to 10,000,000 ticks")
        engine, result = layout.physical(edges, args.backend)
        print(engine, "raw center", result)
    else:
        if u.amount(layout.depth) > 100000000:
            p.error("this command stream is very large, use --lookup for one location")
        print("five-state answer", int(layout.evaluate(edges)))


if __name__ == "__main__":
    main()
