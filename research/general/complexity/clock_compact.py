"""Produce a compact code for the entire raw patch of a register instruction."""

from functools import cache

from research.coupler.stripe_select import (
    coupler_stripe_select_bank_vote_east_ruler_program_drive_return_selector as selector,
)
from research.general.complexity.clock_select import block, loops
from research.general.complexity.succinct import Copies, Join, Lit, bit, encode
from research.general.lamp_stop import carrier29_counter as counter
from research.general.lamp_stop import carrier29_rim_duet_checker as checker
from research.general.rule30.rule30 import Row


def _tape(bits, phase):
    return "".join(counter.slot(int(b), (phase+5*i) % 29)
                   for i, b in reversed(list(enumerate(bits))))


@cache
def _group(d):
    return _tape(str(d)+"0"*28, 53)


def substitute(word):
    """Include the reversal into physical order without expanding a copy."""
    todo = [(word, False)]
    done = []
    while todo:
        node, ready = todo.pop()
        if isinstance(node, Lit):
            done.append(Lit("".join(_group(b) for b in reversed(node.bits))))
        elif isinstance(node, Copies):
            if ready:
                done.append(Copies(node.count, done.pop()))
            else:
                todo.extend(((node, True), (node.block, False)))
        elif ready:
            done.append(Join(done.pop(), done.pop()))
        else:
            todo.extend(((node, True), (node.right, False), (node.left, False)))
    return done.pop()


def interval(word):
    return 20+1024*block(29*word.width)


def command(word, a, b, e):
    """Return the physical patch as a Word, starting at absolute site −2054."""
    if any(x not in (0, 1) for x in (a, b, e)):
        raise ValueError("expected three bits")
    y = selector.panel(0, 1, a, b, 1-e)
    data = "".join(str(y[i] ^ (y[i+1] | y[i+2])) for i in range(-35, -1))
    west = data + checker.converter() + _tape("00", 23)
    header = counter.board("", True).data[:20]
    reserve = 7*interval(word)-word.width-1
    slots = Join(Join(Lit(_tape("0"*23, 53)), Copies(reserve, Lit(_group("0")))),
                 Join(substitute(word), Lit(_tape("1"*6, 23))))
    return Join(Lit(west), Join(slots, Lit(header)))


def site(body, i):
    j = i+2054
    if j < 0:
        return 0
    if j >= body.width:
        return counter.board("", True)[19+(j-body.width) % 35]
    return bit(body, j)


def materialize(body, limit=5_000_000):
    """Expand only small installed rows, including the header and both tails."""
    if body.width > limit:
        raise ValueError("physical patch exceeds expansion limit")
    stack = [body]
    chunks = []
    while stack:
        w = stack.pop()
        if not w.width:
            continue
        if isinstance(w, Lit):
            chunks.append(w.bits)
        elif isinstance(w, Join):
            stack.extend((w.right, w.left))
        else:
            stack.extend([w.block]*w.count)
    east = "".join(str(site(body, -2054+body.width+i)) for i in range(35))
    return Row("".join(chunks), -2054, "0", east)


def output(word):
    t = 8192*loops(29*word.width)+450
    return t, t-2052


if __name__ == "__main__":
    operand = Join(Copies(1 << 120, Lit("00")), Lit("1"))
    patch = command(operand, 1, 0, 0)
    print("Operand code length", 3+len(encode(operand)))
    print("Patch code length", len(encode(patch)))
    print("Expanded sites", patch.width)
    print("External read tick and site", *output(operand))
