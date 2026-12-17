"""Three children, one XOR register and a local report. Symbolic source only."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.penta.counter.penta_counter import Symbol, TRANSFER, alphabet, controller, encode


class Token(NamedTuple):
    layer: str
    symbol: Symbol


def tokens(p):
    return [Token(layer, a) for layer in ("base", "relay", "clear")
            for a in alphabet(len(p))]


def base(symbols):
    return tuple(Token("base", a) for a in symbols)


def toggle(p, token):
    if token is None:
        return False
    layer, a = token
    if layer == "base" and a.tag == "current":
        op = p[a.pc][0]
        return (op in ("decX", "decY") and a.reg == (op == "decY")
                and a.cell.upper() in ("L", "R"))
    if layer in ("base", "clear") and a.tag == "answer":
        return a.reg
    return False


def alert(p, token):
    if token is None:
        return False
    layer, a = token
    return layer == "base" and a.tag == "current" and p[a.pc][0] == "halt"


def emit(p, q, token):
    if token is None:
        return ()
    layer, a = token
    if layer == "base":
        if a.tag == "current":
            return (token,) if alert(p, token) else base(controller(p, q, a).output)
        return (Token("relay", a),)
    if layer == "relay":
        if a.tag == "pending":
            a, = controller(p, q, a).output
        return (Token("clear", a),)
    if layer == "clear":
        return base(controller(p, q, a).output if a.tag == "answer" else (a,))
    raise ValueError("unknown layer")


def visit(p, q, token):
    out = emit(p, q, token)
    return q ^ toggle(p, token), out + (None,)*(3-len(out)), alert(p, token) and not q


def pass_once(p, q, word, *, padded=False):
    new, positions = [], []
    for j, a in enumerate(word):
        q, out, hit = visit(p, q, a)
        if hit:
            positions.append(j)
        new.extend(b for b in out if padded or b is not None)
    return q, tuple(new), positions


def live(p, pc, x, y, visits):
    """Execute by parent date alone. The children are still stored externally."""
    initial = base(encode(pc, x, y))
    past, q = [], False
    for j in range(visits):
        if j < len(initial):
            a = initial[j]
        else:
            parent, child = divmod(j-len(initial), 3)
            a = past[parent][child]
        q, children, report = visit(p, q, a)
        past.append(children)
        yield a, q, children, report


if __name__ == "__main__":
    parser = ArgumentParser(description="Transfer X to Y and report on halt.")
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    args = parser.parse_args()
    phase, tape = False, base(encode(0, args.x, args.y))
    print("scan  phase  symbols  reports")
    for i in range(5*args.x+7):
        count = len(tape)
        phase, tape, alarms = pass_once(TRANSFER, phase, tape)
        print(f"{i:4}  {int(phase):5}  {count:7}  {len(alarms):7}")
