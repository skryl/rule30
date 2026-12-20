"""Linear Rule 30 evaluator for unbounded-fan-in CNFs and DNFs.

A literal is (key, negated). The Boolean outer operator is True for CNF,
False for DNF. The same assignment supplies all copies of the same key.
Every literal has one plain input site, even for negative occurrences.
"""
from argparse import ArgumentParser
from collections.abc import Hashable, Mapping, Sequence
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import HEAD, field
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_trio import WORDS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

Literal = tuple[Hashable, bool]
Formula = Sequence[Sequence[Literal]]
Assignment = Mapping[Hashable, bool]
TILES = (field("0"), field("1"), WORDS[1])
BOOT = f"{HEAD[0]:016b}"[::-1] + field("0000")


def tiles(seq: str) -> str:
    return "".join(TILES[int(c)] for c in seq)


GATE = tuple(WORDS[1] + tiles(w) for w in ("1010000", "200010"))
CLOSE = tiles("2002100000")


def time(formula: Formula) -> int:
    return 33 + 96 * sum(map(len, formula)) + 120 * len(formula)


def offset(formula: Formula) -> int:
    return 39 + 48 * sum(map(len, formula)) + 66 * len(formula)


def pins(formula: Formula) -> list[tuple[int, Hashable]]:
    """(Site, key) in literal occurrence order, in physical coordinates."""
    answer = []
    site = offset(formula) - 72 - 17
    for clause in formula:
        for key, _ in clause:
            answer.append((site, key))
            site -= 144
        site -= 186
    return answer


@dataclass(frozen=True)
class Layout:
    blank: Row
    inputs: tuple[tuple[int, Hashable], ...]
    ticks: int

    def install(self, assignment: Assignment) -> Row:
        """Only copy unsigned input bits to their time-zero sites."""
        data = list(self.blank.data)
        for site, key in self.inputs:
            data[site - self.blank.start] = "1" if assignment[key] else "0"
        return Row("".join(data), self.blank.start)


def align(raw: str) -> str:
    """Eight fixed local alignment layers on a zero-input template."""
    x = int(raw[::-1], 2)
    for _ in range(8):
        x ^= (x << 1) | (x << 2)
    return f"{x % (1 << len(raw)):0{len(raw)}b}"


def compile_formula(outer: bool, formula: Formula) -> Layout:
    """One fixed mask for every assignment, including empty formulas."""
    pieces = [BOOT]
    for clause in formula:
        pieces.extend(GATE[bool(neg) ^ outer] for _, neg in clause)
        pieces.append(CLOSE)
    pieces.append(str(int(outer)))
    ticks = time(formula)
    row = Row(align("".join(pieces)), -ticks)
    inputs = tuple(pins(formula))
    assert len(row.data) == ticks + offset(formula) + 1
    assert all(row[site] == 0 for site, _ in inputs)
    return Layout(row, inputs, ticks)


def seed(outer: bool, formula: Formula, assignment: Assignment) -> Row:
    return compile_formula(outer, formula).install(assignment)


def eval_formula(outer: bool, formula: Formula, assignment: Assignment) -> bool:
    """Independent Boolean reference."""
    combine, inside = (all, any) if outer else (any, all)
    return combine(inside(bool(assignment[k]) ^ neg for k, neg in c) for c in formula)


def observe(layout: Layout, assignment: Assignment, *, backend="auto") -> tuple[str, bool]:
    engine, cells = sample(layout.install(assignment), [(layout.ticks, 0, 1)], backend)
    return engine, cells[0] == "1"


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--dnf", action="store_true")
    p.add_argument("--assignment", default="011")
    p.add_argument("--backend", default="auto")
    p.add_argument("clauses", nargs="*", help="quoted space-separated signed one-based indices")
    args = p.parse_args()
    formula = [[(abs(int(i)), int(i) < 0) for i in c.split()]
               for c in args.clauses or ["1 -2 3", "-1 2", "2 -3"]]
    outer = not args.dnf
    assignment = {i: bit == "1" for i, bit in enumerate(args.assignment, 1)}
    layout = compile_formula(outer, formula)
    engine, result = observe(layout, assignment, backend=args.backend)
    assert result == eval_formula(outer, formula, assignment)
    print(f"{engine}  {len(layout.blank.data)} sites  {len(layout.inputs)} pins")
    print(f"site 0 at t={layout.ticks} gives {int(result)}")


if __name__ == "__main__":
    main()
