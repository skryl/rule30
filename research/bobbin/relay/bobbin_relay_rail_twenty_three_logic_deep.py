"""Depth-three AND/OR/AND and OR/AND/OR formulas on one ordinary Rule 30 orbit.

Each group and each term has arbitrary finite fan-in. Positive and
negative occurrences use exactly the same input pin coordinate.
"""
from argparse import ArgumentParser
from collections.abc import Hashable, Sequence

from research.bobbin.relay.bobbin_relay_rail_twenty_three_logic import (
    BOOT, Assignment, Formula, Layout, align, eval_formula, observe, tiles,
)
from research.general.rule30.rule30 import Row

Circuit = Sequence[Formula]
ENTER = tiles("0")
LEAVE = tiles("000")
GATES = tuple(tiles("0002" + w) for w in ("000202100000", "1000002100000"))
STOP = tiles("200000")
RESET = tiles("000200220")


def _counts(f: Circuit):
    return sum(len(c) for g in f for c in g), sum(map(len, f)), len(f)


def time(f: Circuit) -> int:
    literals, terms, groups = _counts(f)
    return 69 + 192 * literals + 72 * terms + 120 * groups


def offset(f: Circuit) -> int:
    literals, terms, groups = _counts(f)
    return 59 + 98 * literals + 32 * terms + 66 * groups


def pins(f: Circuit) -> list[tuple[int, Hashable]]:
    result = []
    z = offset(f) - 86 - 59
    for g in f:
        for c in g:
            for key, _ in c:
                result.append((z, key))
                z -= 290
            z -= 104
        z -= 186
    return result


def compile_circuit(outer: bool, f: Circuit) -> Layout:
    pieces = [BOOT, ENTER]
    for g in f:
        for c in g:
            pieces.extend(GATES[bool(neg) ^ (not outer)] for _, neg in c)
            pieces.append(STOP)
        pieces.append(RESET)
    pieces.extend([LEAVE, str(int(outer))])
    ticks = time(f)
    row = Row(align("".join(pieces)), -ticks)
    inputs = tuple(pins(f))
    assert len(row.data) == ticks + offset(f) + 1
    assert all(row[site] == 0 for site, _ in inputs)
    return Layout(row, inputs, ticks)


def seed(outer: bool, f: Circuit, assignment: Assignment) -> Row:
    return compile_circuit(outer, f).install(assignment)


def eval_circuit(outer: bool, f: Circuit, assignment: Assignment) -> bool:
    return (all if outer else any)(eval_formula(not outer, g, assignment) for g in f)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--dual", action="store_true")
    p.add_argument("--assignment", default="011")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    f = [
        [[("x", False), ("y", True)], [("z", False)]],
        [[("x", True), ("z", False)], [("x", False), ("y", False)]],
        [[("y", False)], [("z", True)]],
    ]
    outer = not args.dual
    assignment = dict(zip("xyz", [b == "1" for b in args.assignment], strict=True))
    layout = compile_circuit(outer, f)
    engine, bit = observe(layout, assignment, backend=args.backend)
    assert bit == eval_circuit(outer, f, assignment)
    print(f"{engine}  {len(layout.blank.data)} sites  {len(layout.inputs)} pins")
    print(f"site 0 at t={layout.ticks} gives {int(bit)}")


if __name__ == "__main__":
    main()
