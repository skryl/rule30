"""Compile Boolean formulas without evaluating them in the installer."""

import ast
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.lamp_stop import quint_alarm
from research.two.barrington.two_barrington import PAIR

# Cycle order a, ai, b, bi, c, ci matches Two.Barrington.
WORDS = ("PQP", "PPQPP", "PPPPQ", "QQPP", "PPQQ", "QPPPP")


def parse(source):
    """Read bit names, 0, 1, ~, & and |. Names are never executed."""
    def tree(t):
        if isinstance(t, ast.Name):
            return ("atom", t.id)
        if isinstance(t, ast.Constant) and t.value in (0, 1):
            return ("neg", ("zero",)) if t.value else ("zero",)
        if isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.Invert):
            return ("neg", tree(t.operand))
        if isinstance(t, ast.BinOp):
            if isinstance(t.op, ast.BitAnd):
                return ("both", tree(t.left), tree(t.right))
            if isinstance(t.op, ast.BitOr):
                return ("neg", ("both", ("neg", tree(t.left)), ("neg", tree(t.right))))
        raise ValueError("expected names, bits, ~, & or |")

    return tree(ast.parse(source, mode="eval").body)


def controls(f, cycle=0, negative=True):
    """Yield (name or None, invert, letter), independently of the assignment."""
    kind = f[0]
    if kind == "neg":
        yield from controls(f[1], cycle, not negative)
        return
    if kind == "atom":
        for op in WORDS[cycle]:
            yield f[1], negative, op
        return
    if kind == "both":
        a, b = PAIR[cycle ^ negative]
        for child, c in ((f[1], a), (f[2], b), (f[1], a ^ 1), (f[2], b ^ 1)):
            yield from controls(child, c, False)
    elif kind != "zero":
        raise ValueError(f"unknown operation {kind!r}")
    if negative:
        for op in WORDS[cycle]:
            yield None, False, op


def issue(script, assignment):
    """Each choice reads at most one name. Inactive letters still cost 30 ticks."""
    return "".join(op if name is None or bool(assignment[name]) ^ flip else "I"
                   for name, flip, op in script)


@dataclass(frozen=True)
class Program:
    letters: str
    cut: int | None

    def wire(self):
        if self.cut is None:
            raise ValueError("only a pair of formulas has an intermediate wire")
        return 30*self.cut, quint_alarm.origin(len(self.letters))-12*self.cut-4

    def replay(self, *, flip=False, scan=False, backend="auto"):
        return quint_alarm.replay(self.letters, 1, polarity=self.cut is not None,
                                  flip=self.wire() if flip else None,
                                  scan=scan, backend=backend)


def prepare(f, assignment, g=None, other=None):
    first = issue(controls(f), assignment)
    if g is None:
        return Program(first, None)
    second = issue(controls(g, 2, False), assignment if other is None else other)
    return Program(first+second+"P", len(first))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("first")
    cli.add_argument("second", nargs="?")
    cli.add_argument("--high", nargs="*", default=[], help="all other names are low")
    cli.add_argument("--flip", action="store_true", help="invert the intermediate cell")
    cli.add_argument("--scan", action="store_true", help="check every tick through date+1")
    args = cli.parse_args()
    f = parse(args.first)
    g = parse(args.second) if args.second is not None else None
    values = {name: name in args.high for q in (f, g) if q is not None
              for name, _, _ in controls(q) if name is not None}
    program = prepare(f, values, g)
    print("commands", program.letters)
    if program.cut is not None:
        print("wire tick and site", *program.wire())
    print(program.replay(flip=args.flip, scan=args.scan))
