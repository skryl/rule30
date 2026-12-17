"""Compile signed polynomials into physical Rule 30 zero tests."""
import argparse
import ast
from dataclasses import dataclass
import json

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.general.zero.zero_test import H, GUARD, TRIT, preload, wire

UNIT = "BPBNAB"


def letter(u, sign):
    # Each alternative costs 2*len(u)+8. The inner block is copied unchanged.
    if sign == "+":
        return "A"+u+"A"+"ABA"+u+"ABA"
    if sign == "-":
        return "AB"+u+"BA"+"BA"+u+"AB"
    if sign == ".":
        return "AA"+u+"B"+u+"B"+"AA"+"AA"
    raise ValueError("inputs are sign words over + - .")


@dataclass(frozen=True)
class Expr:
    op: str
    a: object = None
    b: object = None

    def scale(self, inputs, u):
        if self.op == "one":
            return u
        if self.op == "var":
            return "".join(letter(u, sign) for sign in inputs[self.a])
        if self.op == "neg":
            return "B"+self.a.scale(inputs, u)+"B"
        if self.op == "add":
            return self.a.scale(inputs, u)+self.b.scale(inputs, u)
        if self.op == "mul":
            return self.a.scale(inputs, self.b.scale(inputs, u))
        raise ValueError("unknown operation")

    def cost(self, lengths, n=len(UNIT)):
        if self.op == "one":
            return n
        if self.op == "var":
            return lengths[self.a]*(2*n+8)
        if self.op == "neg":
            return self.a.cost(lengths, n)+2
        if self.op == "add":
            return self.a.cost(lengths, n)+self.b.cost(lengths, n)
        if self.op == "mul":
            return self.a.cost(lengths, self.b.cost(lengths, n))
        raise ValueError("unknown operation")

    def program(self, inputs):
        return self.scale(inputs, UNIT)

    def squared(self):
        return Expr("mul", self, self)


def parse(source):
    """Read the expression grammar without executing input as Python."""
    def visit(t):
        if isinstance(t, ast.Name):
            return Expr("var", t.id)
        if isinstance(t, ast.Constant) and type(t.value) is int and t.value == 1:
            return Expr("one")
        if isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.USub):
            return Expr("neg", visit(t.operand))
        if isinstance(t, ast.BinOp):
            if isinstance(t.op, ast.Add):
                return Expr("add", visit(t.left), visit(t.right))
            if isinstance(t.op, ast.Sub):
                return Expr("add", visit(t.left), Expr("neg", visit(t.right)))
            if isinstance(t.op, ast.Mult):
                return Expr("mul", visit(t.left), visit(t.right))
        raise ValueError("use variables, 1, parentheses, +, - and *")
    return visit(ast.parse(source, mode="eval").body)


def slot(n):
    return (54*n+18+31)//32


def encode(expr, inputs, future="", right="0"):
    """Place the answer at the origin. The scheduled tick uses lengths only."""
    squared = expr.squared()
    n = squared.cost({k: len(v) for k, v in inputs.items()})
    tick = 384*slot(n)+36
    program = squared.program(inputs)
    assert len(program) == n
    packets = program*3+"B"+" "*(32*slot(n)-(54*n+18))
    patch = preload(tick, future)
    data = patch+H+GUARD+wire(packets)+TRIT.states[1]
    return Row(data, -len(patch)-tick-8, "0", right), tick


def replay(expr, inputs, backend="auto", right="0"):
    row, tick = encode(expr, inputs, right=right)
    name, (raw,) = sample(row, [(tick, -8, 16)], backend)
    trit = TRIT.states.index(raw)
    if trit != int(raw[8]):
        raise AssertionError("unexpected answer trit")
    return dict(backend=name, cells=len(row.data), tick=tick, site=0,
                raw=raw, bit=trit, zero=trit == 0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("expr", help="polynomial, for example x*y-z")
    parser.add_argument("bindings", nargs="*", help="one sign word per variable, e.g. x=++-")
    parser.add_argument("--backend", choices=["auto","scalar","avx2","avx512","python"], default="auto")
    parser.add_argument("--size", action="store_true", help="predict size and ticks without building the seed")
    args = parser.parse_args()
    try:
        expression = parse(args.expr)
        binds = dict(b.split("=", 1) for b in args.bindings)
        n = expression.squared().cost({k: len(v) for k, v in binds.items()})
        if args.size:
            print(json.dumps(dict(packets=n, tick=384*slot(n)+36)))
        else:
            print(json.dumps(replay(expression, binds, args.backend)))
    except (ValueError, KeyError, SyntaxError) as e:
        parser.error(str(e))
