"""Classify regularity of every three-entry marked CTS language."""
from __future__ import annotations

import argparse
from dataclasses import dataclass

from research.compass.triad.compass_triad import Program, Table


@dataclass(frozen=True)
class Recipe:
    a: int
    b: int
    da: int
    db: int
    k: int
    residue: int

    @property
    def delta(self):
        return (2-self.b) % 3

    @property
    def base(self):
        return (self.a-self.delta-self.residue) % 3

    def gap(self, scale, p, q):
        d = self.da*scale % 3
        steps = next(i for i in range(3) if (p+i*d) % 3 == q % 3)
        return (self.a,)*steps

    def block(self, scale, target):
        p = (target-self.residue) % 3
        left = self.gap(scale, self.base, p)
        right = self.gap(scale, p+self.db*scale, self.base)
        return left+(self.b,)+right

    def tower(self, n, *, left):
        if n < 0:
            raise ValueError("negative level")
        word = self.gap(self.k**n, self.base, self.base+self.delta) if left else (self.b,)
        for j in reversed(range(n)):
            blocks = [self.block(self.k**j, a) for a in range(3)]
            word = tuple(c for a in word for c in blocks[a])
        return word


def recipe(program, mark):
    table = Table.compile(program, mark)
    for a, b in ((0, 1), (1, 0)):
        k = len(table.rules[b])
        if (not table.rules[a] and table.moves[a] and len(set(table.rules[b])) == 1
                and k % 3 and (k == 1 or not table.moves[b])):
            return Recipe(a, b, table.moves[a], table.moves[b], k, table.rules[b][0])
    return None


def encode(colors):
    return "".join(("100", "010", "001")[a] for a in colors)


def witnesses(program, mark, n, m):
    if not 0 <= n < m:
        raise ValueError("need 0 <= n < m")
    r = recipe(program, mark)
    if r is None:
        raise ValueError("this table has a regular mark language")
    pad = "0"*((mark-2) % 3)
    first = pad+encode(r.tower(n, left=True))
    second = pad+encode(r.tower(m, left=True))
    suffix = encode(r.tower(m, left=False))+"0"*r.base
    return first, second, suffix


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="0,100,")
    parser.add_argument("--mark", type=int, default=2)
    parser.add_argument("--levels", type=int, nargs=2, metavar=("N", "M"))
    args = parser.parse_args()
    program = Program(tuple(args.rules.split(",")))
    r = recipe(program, args.mark)
    print("regular" if r is None else f"nonregular {r}")
    if args.levels:
        from research.compass.trim.compass_trim import first
        left, other, suffix = witnesses(program, args.mark, *args.levels)
        for title, word in (("lower", left+suffix), ("equal", other+suffix)):
            print(title, "input bits", len(word), "first marked pass", first(program, args.mark, word))
