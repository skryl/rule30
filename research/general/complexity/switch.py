"""Conditional logspace interface. REFLECT is hypothetical.

Simulate the abstract instruction stream, including safety checks.
This module cannot replay a physical Rule 30 zero-controlled exchange.
"""
from argparse import ArgumentParser
from itertools import chain

from research.bobbin.logic_return.bobbin_logic_return_tail_prime_finger import UPDATE

REFLECT = "reflect"
ACROSS = tuple("010101")
RETREAT = ("+2", REFLECT, "-0")
ADVANCE = ("+0", REFLECT, "-2")


def lift(op, bit):
    test = tuple("0"+str(int(bit))+"000")
    return 2*(test+(op,)+test+ACROSS)


def offer(i, bit):
    """Enable an adjacent swap on i,i+1. Each reflect sees label 0 or 2."""
    if i < 0 or bit not in (False, True):
        raise ValueError("bad switch")
    gate = lift("+4", bit)+(REFLECT,)+lift("-4", bit)+(REFLECT,)
    return RETREAT*(i+1)+gate+ADVANCE*(i+1)


def run(program, state=2, count=0):
    for op in program:
        if op == REFLECT:
            if state not in (0, 2):
                raise ValueError("the conjectured gate is only defined on two states")
            if count == 0:
                state = 2-state
        elif op in ("0", "1"):
            state = UPDATE[int(op)][state]
        elif op[0] in "+-" and len(op) == 2 and op[1] in "01234":
            if state == int(op[1]):
                count += 1 if op[0] == "+" else -1
                if count < 0:
                    raise ValueError("underflow")
        else:
            raise ValueError("unknown instruction")
    return state, count


def execute(network):
    return run(chain(ADVANCE, chain.from_iterable(offer(i, b) for i, b in network)))


def follow(network, x=0):
    """Reference solution of the routing problem."""
    for i, bit in network:
        if bit and x in (i, i+1):
            x = i+(x == i)
    return x


def exchange(i, j, enabled):
    if not 0 <= i < j:
        raise ValueError("invalid indices")
    for k in chain(range(i, j), range(j-2, i-1, -1)):
        yield k, enabled


def layer(image):
    """Arbitrary permutation, with all addresses independent of its entries."""
    m = len(image)
    for i in range(m):
        for j in range(m):
            yield from exchange(i, m+j, image[i] == j)
    for i in range(m):
        yield from exchange(i, m+i, True)


def ordered(next_vertex, s, t):
    """Promise problem ORD with vertices 1..n. Zero denotes the missing successor.

    The generator uses only adjacency tests, a first-vertex test and
    fixed address loops. It never follows the input line to answer ORD.
    """
    n = len(next_vertex)
    if not (1 <= s <= n and 1 <= t <= n and s != t):
        raise ValueError("expected two different vertices")
    roots = [v for v in range(1, n+1) if v not in next_vertex]
    if len(roots) != 1:
        raise ValueError("must have one head")
    image = []
    for v, successor in enumerate([roots[0], *next_vertex]):
        for flag in range(3):
            if v == s:
                flag = (1, 0, 2)[flag]
            if v == t:
                flag = (0, 2, 1)[flag]
            image.append(3*successor+flag)
    for _ in range(n+1):
        yield from layer(image)
    yield 0, True


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("switches", nargs="+", help="index,bit pairs, for example 0,1 1,1")
    net = [tuple(map(int, item.split(","))) for item in ap.parse_args().switches]
    state, count = execute(net)
    if (state, count) != (0, follow(net)):
        raise AssertionError("unexpected simulation")
    print("Conditional model only. Physical REFLECT is open.")
    print("Final position", count)


if __name__ == "__main__":
    main()
