"""Finite stationary first-halt rows. Leave selected table entries free.

Rows in the free set may change even their operation. Prefix generation
sees only the other rows, the entry label and the declared capacity.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from functools import lru_cache

from research.double.live_grid.double_live_grid import Instruction, State
from research.two.column.two_column import IDLE, prescribe, replay as orbit, wire
from research.two.column_machine.two_column_machine import _box, _repeats, _validate, capacity
from research.two_reach.pool.two_reach_pool import _extend, catalog, prefixes


TRANSFER = (Instruction("incX", 1), Instruction("decY", 0, 4),
            Instruction("incY", 3), Instruction("decX", 2, 1),
            Instruction("decX", 3, 5), Instruction("halt"))


def date(x, y):
    """First halt depth of the displayed transfer table."""
    if min(x, y) < 0:
        raise ValueError("negative operand")
    n = x+y+1
    return 2*n*n+n+2*y+3


def gate_limit(size):
    if size < 1:
        raise ValueError("empty operand range")
    return date(size-1, size-1)+1


def recover(size, tick):
    """Recover both operands from a hit on TRANSFER with free label 4."""
    if tick < 0:
        return None
    _, ends = schedule(TRANSFER, State(0, 0, 0), size, (4,))
    h = bisect_right(ends, tick)
    for x in range(size):
        for y in range(size):
            if h == date(x, y):
                return x, y
    return None


def limit(program, size, pc=0):
    """Uniform, paired-increment and component-wise sufficient cutoffs."""
    _validate(program)
    m = len(program)
    if not m or size < 1:
        raise ValueError("empty table or operand range")
    narrow = m*((m+1)*(2*size+25))**2
    if m <= 6:
        y = size+m
        x = size+m*y
        return max(m*(2*m+2)*size, m*x*y+m*(x+m+1), narrow)
    for name in ("incX", "incY"):
        if sum(op.kind == name and program[op.positive].kind != "halt"
               for op in program) > 1:
            from research.two.column_regions.two_column_regions import limit as ranked
            bound = ranked(program, pc, size)
            if bound is None:
                raise ValueError("no first-halt certificate for this table")
            return bound
    return narrow


def _signature(op):
    if op.kind == "halt":
        return Instruction("halt")
    if op.kind.startswith("inc"):
        return Instruction(op.kind, op.positive)
    return op


@lru_cache(maxsize=4096)
def _reachable(rows, pc):
    """Forget magnitude, keeping the two zero tests. A positive debit
    can either stay positive or reach zero. An unreachable HALT is safe
    to discard for every concrete starting pair and surviving table.
    """
    ops = catalog(len(rows))
    todo = [(pc, x, y) for x in (0, 1) for y in (0, 1)]
    seen = set()
    while todo:
        q, x, y = node = todo.pop()
        if node in seen:
            continue
        seen.add(node)
        mask = rows[q]
        if mask & 1:
            return True
        while mask:
            bit = mask & -mask
            mask ^= bit
            op, nxt, zero = ops[bit.bit_length()-1]
            if op == "incX":
                todo.append((nxt, 1, y))
            elif op == "incY":
                todo.append((nxt, x, 1))
            elif op == "decX":
                if x:
                    todo.extend(((nxt, 1, y), (nxt, 0, y)))
                else:
                    todo.append((zero, x, y))
            elif y:
                todo.extend(((nxt, x, 1), (nxt, x, 0)))
            else:
                todo.append((zero, x, y))
    return False


@lru_cache(maxsize=32)
def _layout(template, pc, size, cutoff):
    m = len(template)
    ops = catalog(m)
    all_rows = (1 << len(ops))-1
    masks = tuple(all_rows if op is None else 1 << ops.index(op) for op in template)
    frontier = [prefixes(m, pc, 0)[0]._replace(rows=masks)]
    used = []
    for h in range(cutoff):
        if not frontier:
            break
        for a in frontier:
            if a.rows[a.place[0]] & 1:
                used.append((h, _box(a, pc)))
        frontier = [v for a in frontier for v in _extend(m, a)
                    if v.path[-1][0] != "wait" and any(x & 1 for x in v.rows)
                    and all(d is None or 1-d < size for d in v.bounds[::2])
                    and _reachable(v.rows, pc) and not _repeats(pc, v.path)]
    return tuple(used)


def layout(program, pc, size, free=()):
    """List only the non-idle jobs, retaining their source dates."""
    cutoff = limit(program, size, pc)
    free = frozenset(free)
    if not all(0 <= q < len(program) for q in free) or not 0 <= pc < len(program):
        raise ValueError("label outside the table")
    template = tuple(None if q in free else _signature(op) for q, op in enumerate(program))
    if template == TRANSFER[:4]+(None, TRANSFER[5]) and pc == 0:
        cutoff = gate_limit(size)
    return _layout(template, pc, size, cutoff)


def schedule(program, state, size=None, free=()):
    """Return the trial stream and exclusive end tick of each retained stage."""
    if size is None:
        size = capacity(state)
    if not 0 <= max(state.x, state.y) < size or min(state.x, state.y) < 0:
        raise ValueError("operand outside declared range")
    trials, ends = [], []
    for h, job in layout(program, state.pc, size, free):
        while len(ends) < h:
            trials.append(IDLE)
            ends.append(13*len(trials))
        trials.append(job.trial(program, state.x, state.y))
    if trials:
        trials.append(IDLE)
        ends.append(13*len(trials))
    return tuple(trials), tuple(ends)


def complete(program, state, size=None, free=(), *, backend="auto"):
    return prescribe(wire(schedule(program, state, size, free)[0]), backend)


def replay(program, state, size=None, free=(), *, backend="auto"):
    trials, ends = schedule(program, state, size, free)
    actual = orbit(trials, backend=backend)
    expected = tuple(13*i+1 for i, trial in enumerate(trials) if all(trial))
    if actual.hits != expected or len(actual.hits) > 1:
        raise AssertionError((actual.hits, expected))
    return actual.hits, ends


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--size", type=int)
    args = parser.parse_args()
    start = State(0, args.x, args.y)
    hits, ends = replay(TRANSFER, start, args.size, free=(4,))
    print(f"{len(ends)} stages, {ends[-1] if ends else 0} ticks, "
          f"{4*ends[-1]+1 if ends else 1} installed sites")
    print(f"stationary hits {hits}")
    if hits:
        size = args.size if args.size is not None else capacity(start)
        print(f"decoded X,Y {recover(size, hits[0])}")
