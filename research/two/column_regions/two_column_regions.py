"""Checkable control-flow rankings for stationary two-counter inputs."""
from argparse import ArgumentParser
from bisect import bisect_right
from typing import NamedTuple

from research.double.live_grid.double_live_grid import Instruction, State
from research.two.column_machine.two_column_machine import _validate, capacity


def exits(op):
    if op.kind == "halt":
        return ()
    if op.kind.startswith("inc"):
        return (op.positive,)
    return (op.positive, op.zero)


def ranks(program):
    """Give each active strongly connected component a sink-first rank.

    HALT and labels with no path to HALT share rank zero.

    Iterative Kosaraju traversal avoids a recursion limit on the program.
    Both DEC exits participate even if the input could only take one.
    """
    _validate(program)
    edges = [exits(op) for op in program]
    incoming = [[] for _ in edges]
    for q, targets in enumerate(edges):
        for t in targets:
            incoming[t].append(q)

    todo = [q for q, op in enumerate(program) if op.kind == "halt"]
    goal = set(todo)
    while todo:
        for i in incoming[todo.pop()]:
            if i not in goal:
                goal.add(i)
                todo.append(i)
    seen = {q for q, op in enumerate(program) if q not in goal or op.kind == "halt"}
    result = [0 if q in seen else -1 for q in range(len(program))]
    order = []
    for start in range(len(program)):
        stack = [(start, False)]
        while stack:
            q, closing = stack.pop()
            if closing:
                order.append(q)
            elif q not in seen:
                seen.add(q)
                stack.append((q, True))
                stack.extend((t, False) for t in incoming[q])
    k = 1
    for start in reversed(order):
        if result[start] != -1:
            continue
        todo = [start]
        while todo:
            q = todo.pop()
            if result[q] == -1:
                result[q] = k
                todo.extend(edges[q])
        k += 1
    return tuple(result)


def canonical(program):
    """Reference implementation of Graph.rank, including tie breaking.

    Counts all labels with smaller keys. For practical use ranks()
    gives the same partition and uses consecutive ranks instead.
    """
    _validate(program)
    forward = []
    goals = {i for i, op in enumerate(program) if op.kind == "halt"}
    for i in range(len(program)):
        todo, seen = [i], {i}
        while todo:
            for j in exits(program[todo.pop()]):
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        forward.append(seen)

    keys = []
    for i, group in enumerate(forward):
        if i in goals or goals.isdisjoint(group):
            keys.append(0)
        else:
            first = min(j for j in group if i in forward[j])
            keys.append(len(group)*len(program)+first+1)
    return tuple(sum(z < k for z in keys) for k in keys)


def simple(program, group):
    """Region.simple applied to the table with all other rows set to HALT."""
    live = {q for q in group if program[q].kind != "halt"}
    closed = True
    counts = {"incX": 0, "incY": 0, "decX": 0, "decY": 0}
    for q in live:
        op = program[q]
        if any(t not in live for t in exits(op)):
            closed = False
        elif op.kind.startswith("inc") or op.positive != op.zero:
            counts[op.kind] += 1
    return (closed or min(counts.values()) == 0
            or (counts["incX"] <= 1 and counts["incY"] <= 1))


def check(program, rank):
    _validate(program)
    if not program or len(rank) != len(program):
        return False
    groups = {}
    for i, op in enumerate(program):
        if (not isinstance(rank[i], int) or rank[i] < 0
                or any(rank[t] > rank[i] for t in exits(op))):
            return False
        groups.setdefault(rank[i], []).append(i)
    return all(simple(program, g) for g in groups.values())


class Budget(NamedTuple):
    stages: int
    capacity: int


def region(labels, size):
    """Transfer.cutoff and Region.capacity, using actual label count."""
    if labels < 1 or size < 1:
        raise ValueError("empty table or operand range")
    y = size+labels
    x = size+labels*y
    tail = labels*(x+labels+1)
    few = labels*(2*labels+2)*size
    width = (labels+1)*(2*size+25)
    return Budget(max(few, labels*x*y+tail, labels*width**2),
                  max(size+few, width, x+tail))


def limit(program, pc, size):
    """None means that this certificate cannot settle the program."""
    if not 0 <= pc < len(program) or size < 1:
        raise ValueError("invalid dimensions")
    rank = ranks(program)
    if not check(program, rank):
        return None
    total = 0
    for _ in range(rank[pc]+1):
        elapsed, size = region(len(program), size)
        total += elapsed
    return total


def cascade(layers):
    """Alternate X→2Y and Y→2X before the six-label transfer."""
    if layers < 0:
        raise ValueError("negative layer count")
    from research.two.column_sheet.two_column_sheet import TRANSFER
    p = []
    for i in range(layers):
        q = 3*i
        debit, credit = ("decY", "incX") if i%2 else ("decX", "incY")
        p.extend((Instruction(debit, q+1, q+3), Instruction(credit, q+2),
                  Instruction(credit, q)))
    offset = len(p)
    for op in TRANSFER:
        if op.kind == "halt":
            p.append(op)
        elif op.kind.startswith("inc"):
            p.append(Instruction(op.kind, offset+op.positive))
        else:
            p.append(Instruction(op.kind, offset+op.positive, offset+op.zero))
    return tuple(p)


if __name__ == "__main__":
    from research.two.column_sheet.two_column_sheet import replay
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("layers", type=int)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    args = parser.parse_args()
    s = State(0, args.x, args.y)
    p = cascade(args.layers)
    hits, ends = replay(p, s)
    print(f"{len(p)} labels, ranks {ranks(p)}")
    print(f"shared cutoff {limit(p, s.pc, capacity(s))}")
    print(f"{len(ends)} retained stages, {ends[-1]} ticks, {4*ends[-1]+1} sites")
    print(f"stationary hit {hits[0]}, source date {bisect_right(ends, hits[0])}")
