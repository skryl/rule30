"""Prefix consistency compiler for fixed-table-size bounded two-counter halting.

The generator receives only label count, start and horizon. A prefix
remembers a set of allowed instructions per label and at most four
thresholds. No input pair or complete program is tried in the generator.
"""
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from research.double.live_grid.double_live_grid import Instruction
from research.double.live_paths.double_live_paths import FINISH, JOIN, MOVES, draft, flag, read, shift
from research.two_feedback.cross.two_feedback_cross import seed


class Prefix(NamedTuple):
    path: tuple
    place: tuple
    rows: tuple
    bounds: tuple


def catalog(labels):
    """All choices at one source label."""
    return ((Instruction("halt"),) +
            tuple(Instruction(k, q) for k in ("incX", "incY") for q in range(labels)) +
            tuple(Instruction(k, q, r) for k in ("decX", "decY")
                  for q, r in product(range(labels), repeat=2)))


@lru_cache(maxsize=16)
def _masks(labels):
    """Bitsets for each edge. A wait is present only at a self-loop."""
    ops = catalog(labels)
    flags = {}
    for d, target in product(MOVES, range(labels)):
        # The wait target is relative to the source, checked on extension.
        entry = "entry", 0, d, 0 if d == "wait" else target
        flags[d, target] = sum(1 << k for k, op in enumerate(ops)
                               if read((op,), 0, 0, entry))
    return (1 << len(ops))-1, flags


def _tighten(bounds, check):
    if check[0] == "one":
        return bounds
    name, d, positive = check
    j = 0 if name == "first" else 2
    i = j+int(not positive)
    old = bounds[i]
    value = d if old is None else (min(old, d) if positive else max(old, d))
    result = bounds[:i]+(value,)+bounds[i+1:]
    lower, upper = result[j:j+2]
    least = 0 if lower is None else max(0, 1-lower)
    return None if upper is not None and least+upper > 0 else result


def _extend(labels, prefix):
    _, masks = _masks(labels)
    q = prefix.place[0]
    for d in MOVES:
        bounds = _tighten(prefix.bounds, flag(prefix.place, d))
        if bounds is None:
            continue
        for target in ((q,) if d == "wait" else range(labels)):
            allowed = prefix.rows[q] & masks[d, target]
            if not allowed:
                continue
            rows = prefix.rows[:q]+(allowed,)+prefix.rows[q+1:]
            edge = d, target
            yield Prefix(prefix.path+(edge,), shift(prefix.place, edge), rows, bounds)


def prefixes(labels, pc, h):
    """One extension round per step. Every returned prefix is feasible."""
    if not 0 <= pc < labels or h < 0:
        raise ValueError("invalid start or horizon")
    mask, _ = _masks(labels)
    live = [Prefix((), (pc, 0, 0), (mask,)*labels, (None,)*4)]
    for _ in range(h):
        live = [child for parent in live for child in _extend(labels, parent)]
    return live


def pool(labels, pc, h):
    return tuple(a.path for a in prefixes(labels, pc, h))


def clause(prefix, pc, shorten=True):
    tests = tuple(draft(pc, prefix.path))
    if not shorten:
        return tests
    # Lean records retains last occurrences, still in chronological order.
    entries = tuple(dict.fromkeys(a for a in reversed(tests[:-1]) if a[0] == "entry"))[::-1]
    records = entries + (("one",),)*(2*len(prefix.rows)-len(entries))
    bounds = tuple(("one",) if d is None else
                   ("first" if i < 2 else "second", d, i % 2 == 0)
                   for i, d in enumerate(prefix.bounds))
    return records+bounds+tests[-1:]


def clauses(labels, pc, h, shorten=True):
    return tuple(clause(a, pc, shorten) for a in prefixes(labels, pc, h))


def program(blocks, table, x, y):
    for tests in blocks:
        for a in tests:
            yield from (0, int(not read(table, x, y, a)), 0, 0)
        yield from JOIN
    yield from FINISH


def duration(blocks):
    return sum(4*len(u)+3 for u in blocks)+4


def cap(labels, h):
    return (2*labels*labels+2*labels+1)**labels*((h+1)*(h+2)//2)


def upper(labels, h, shorten=True):
    return (8*labels+23 if shorten else 8*h+7)*cap(labels, h)+4


def install(blocks, table, x, y):
    return seed(tuple(program(blocks, table, x, y)), 2)


def boundary(row, blocks, index, tests):
    if not 0 <= index < len(blocks) or not 0 <= tests <= len(blocks[index]):
        raise ValueError("invalid clause or test index")
    n = sum(4*len(u)+3 for u in blocks[:index])+4*tests
    k = (len(row.data)-102)//72
    return 546*n+1, 6*k-252*n+72
