"""Fixed stationary word for all two-counter tables. No effective last stage.

A finite schedule is an exact prefix of a single infinite schedule.
A row for the entire orbit is specified cellwise. A finite cut replaces
later trials by idle pulses, even when there are more active trials.
For two or three labels, the complete encoders have sharp stopping rules.
For four labels, a sufficient cutoff of 40 times the capacity is proved.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import islice
from typing import NamedTuple

from research.double.live_grid.double_live_grid import Instruction, State
from research.double.live_paths.double_live_paths import read
from research.two.column.two_column import IDLE, Trial, prescribe, replay, wire
from research.two_reach.first.two_reach_first import batch
from research.two_reach.pool.two_reach_pool import _extend, clause, prefixes


class Box(NamedTuple):
    entries: tuple
    xs: tuple
    ys: tuple
    last: tuple

    def trial(self, program, x, y):
        return Trial(True,
                     all(read(program, 0, 0, a) for a in self.entries),
                     all(read((), x, 0, a) for a in self.xs),
                     all(read((), 0, y, a) for a in self.ys),
                     read(program, 0, 0, self.last))


def capacity(state):
    """Power-of-two operand range, at least two, as in Path.capacity."""
    return 1 << max(1, max(state.x, state.y).bit_length())


def _possible(bounds, size):
    # A lower constraint d means r+d>0. Check the least feasible r.
    r = max([0]+[1-d for _, d, positive in bounds if positive])
    return r < size and all((r+d > 0) == positive for _, d, positive in bounds)


@lru_cache(maxsize=128)
def layout(labels, pc, size, depth):
    """Each job depends only on dimensions, starting label and source depth."""
    if size < 1:
        raise ValueError("expected a nonempty operand range")
    result = []
    for checks in batch(labels, pc, depth):
        xs = tuple(a for a in checks if a[0] == "first")
        ys = tuple(a for a in checks if a[0] == "second")
        if _possible(xs, size) and _possible(ys, size):
            rows = tuple(a for a in checks if a[0] == "entry")
            result.append(Box(rows, xs, ys, checks[-1]))
    return tuple(result)


def _live(prefix, size):
    # A first halt must still have an unused table row. Waits and violated
    # lower bounds are irreversible, even if more edges are later appended.
    return (prefix.path[-1][0] != "wait"
            and any(mask & 1 for mask in prefix.rows)
            and all(d is None or 1-d < size for d in prefix.bounds[::2])
            and _open(prefix))


def _open(prefix):
    # A row still allowing HALT is unused. If the endpoint was already
    # used and every used row is fixed, all exits have occurred: an INC
    # has just one, and choosing one DEC exit leaves every other target
    # available until the opposite branch occurs. Thus the used labels
    # form a closed set, with no possible future first halt.
    return (bool(prefix.rows[prefix.place[0]] & 1)
            or any(not (mask & 1) and mask.bit_count() > 1 for mask in prefix.rows))


def _box(prefix, pc):
    tests = clause(prefix, pc)
    return Box(*(tuple(a for a in tests if a[0] == kind)
                 for kind in ("entry", "first", "second")), tests[-1])


def _repeats(pc, path):
    """A suffix ending at its starting label satisfies Height.skip."""
    end = path[-1][1]
    dx = dy = 0
    zero_x = zero_y = False
    for i in reversed(range(len(path))):
        move = path[i][0]
        dx += (move == "incX")-(move == "decX")
        dy += (move == "incY")-(move == "decY")
        zero_x |= move == "zeroX"
        zero_y |= move == "zeroY"
        if (pc if i == 0 else path[i-1][1]) != end:
            continue
        if dx >= 0 and dy >= 0 and not (dx and zero_x) and not (dy and zero_y):
            return True
    return False


def _blocks(labels, pc, size, stages):
    """Extend live prefixes only, preserving the original sieve's order."""
    if size < 1:
        raise ValueError("expected a nonempty operand range")
    frontier = prefixes(labels, pc, 0)
    for _ in range(stages):
        yield tuple(p for p in frontier if p.rows[p.place[0]] & 1)
        frontier = [c for p in frontier for c in _extend(labels, p)
                    if _live(c, size) and not _repeats(pc, c.path)]


def _triple_blocks(pc, size):
    return _blocks(3, pc, size, max(3*size, size+3))


@lru_cache(maxsize=24)
def triple_layout(pc, size):
    """All three-label path jobs, independent of the table and operand pair."""
    return tuple(tuple(_box(p, pc) for p in block) for block in _triple_blocks(pc, size))


@lru_cache(maxsize=4)
def four_layout(pc, size):
    """All four-label jobs, including empty stages after the last live path."""
    return tuple(tuple(_box(p, pc) for p in block) for block in _blocks(4, pc, size, 40*size))


def decode_pair(pc, size, tick):
    """Read both operands of Route.long from a real detector tick.

    At another table's tick the counts describe the path and need not
    be the initial values. No check of the table or actual orbit is made.
    """
    slot, offset = divmod(tick, 13)
    if slot < 0 or offset != 1:
        return None
    for block in _triple_blocks(pc, size):
        if slot < len(block):
            moves = [e[0] for e in block[slot].path]
            return moves.count("decX"), moves.count("decY")
        if slot == len(block):
            return None
        slot -= len(block)+1
    return None


def _validate(program):
    for op, nxt, zero in program:
        if op not in ("halt", "incX", "incY", "decX", "decY"):
            raise ValueError("unknown operation")
        if op != "halt" and not 0 <= nxt < len(program):
            raise ValueError("invalid destination")
        if op.startswith("dec") and not 0 <= zero < len(program):
            raise ValueError("invalid zero exit")


def _table_schedule(program, state, size, labels, build):
    if size is None:
        size = capacity(state)
    if len(program) != labels or not (0 <= state.pc < labels and
                                      0 <= state.x < size and 0 <= state.y < size):
        raise ValueError(f"expected a {labels}-label program and covered initial state")
    _validate(program)
    trials, ends = [], []
    for block in build(state.pc, size):
        trials.extend(job.trial(program, state.x, state.y) for job in block)
        trials.append(IDLE)
        ends.append(13*len(trials))
    return tuple(trials), tuple(ends)


def triple_schedule(program, state, size=None):
    """An exact source-independent cutoff for every three-label program."""
    return _table_schedule(program, state, size, 3, triple_layout)


def four_schedule(program, state, size=None):
    """A sufficient source-independent cutoff for every four-label program."""
    return _table_schedule(program, state, size, 4, four_layout)


def complete_four(program, state, size=None):
    """The full finite four-label input, independent of any halting answer."""
    trials, _ = four_schedule(program, state, size)
    return prescribe(wire(trials))


def complete_triple(program, state, size=None):
    """Exact finite row for every three-label table, with no horizon argument."""
    trials, _ = triple_schedule(program, state, size)
    return prescribe(wire(trials))


def stages(program, state, size=None):
    """No search for success. Always yield one finite block per depth."""
    if size is None:
        size = capacity(state)
    if not (0 <= state.pc < len(program) and 0 <= state.x < size and 0 <= state.y < size):
        raise ValueError("label or operand outside the declared range")
    h = 0
    while True:
        if len(program) == 2 and h >= 2:
            if h > size:
                yield (IDLE,)
            else:
                # Twin.direct proves the two remaining paths and their order.
                q, x, y = state
                r = 1-q
                halt = program[r].kind == "halt"
                yield (Trial(True, program[q] == Instruction("decX", q, r),
                             x == h-1, True, halt),
                       Trial(True, program[q] == Instruction("decY", q, r),
                             True, y == h-1, halt),
                       IDLE)
        else:
            jobs = layout(len(program), state.pc, size, h)
            yield tuple(job.trial(program, state.x, state.y) for job in jobs)+(IDLE,)
        h += 1


def schedule(program, state, n, size=None):
    """First n source stages, starting at depth zero. Endpoints are ticks."""
    if n < 0:
        raise ValueError("negative stage count")
    trials, ends = [], []
    for block in islice(stages(program, state, size), n):
        trials.extend(block)
        ends.append(13*len(trials))
    return tuple(trials), tuple(ends)


def pair_schedule(program, state, size=None):
    """The entire non-idle part for two labels, including the last delimiter."""
    if len(program) != 2:
        raise ValueError("pair schedule requires two labels")
    _validate(program)
    if size is None:
        size = capacity(state)
    return schedule(program, state, size+1, size)


def complete_pair(program, state, size=None):
    """Exact finite row for every two-label table, with no horizon argument."""
    trials, _ = pair_schedule(program, state, size)
    return prescribe(wire(trials))


def cell(program, state, site, size=None):
    """A single initial site of the unbounded simulation, with no last stage."""
    if site > 0:
        return 0
    trace = ""
    for block in stages(program, state, size):
        trace += wire(block)
        if len(trace) > -site:
            return prescribe(trace[:1-site])[site]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("stages", type=int, nargs="?",
                        help="stop after this many stages (default: exact row)")
    parser.add_argument("--size", type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--drain", metavar="Y", type=int,
                      help="use the three-label table with second operand Y")
    mode.add_argument("--transfer", metavar="Y", type=int,
                      help="use the four-label transfer with second operand Y")
    args = parser.parse_args()
    if args.transfer is not None:
        program = (Instruction("incX", 1), Instruction("decY", 0, 2),
                   Instruction("decX", 1, 3), Instruction("halt"))
        start = State(0, args.x, args.transfer)
        compile_all = four_schedule
    elif args.drain is None:
        program = (Instruction("decX", 0, 1), Instruction("halt"))
        start = State(0, args.x, 0)
        compile_all = pair_schedule
    else:
        program = (Instruction("decX", 0, 1), Instruction("decY", 0, 2), Instruction("halt"))
        start = State(0, args.x, args.drain)
        compile_all = triple_schedule
    if args.stages is None:
        trials, ends = compile_all(program, start, args.size)
    else:
        trials, ends = schedule(program, start, args.stages, args.size)
    r = replay(trials)
    assert r.column == wire(trials)+"1"*21
    print(f"{len(trials)} trials, {52*len(trials)+1} cells in the finite cut")
    print(f"stage endpoints {ends}")
    print(f"stationary hits {r.hits}")
    if args.drain is not None and r.hits:
        size = capacity(start) if args.size is None else args.size
        print(f"decoded operands {decode_pair(0, size, r.hits[0])}")
