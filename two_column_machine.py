"""Fixed stationary word for all two-counter tables. No effective last stage.

A finite schedule is an exact prefix of a single infinite schedule.
A row for the entire orbit is specified cellwise. A finite cut replaces
later trials by idle pulses, even when there are more active trials.
For two labels only, complete_pair has a proved sharp stopping rule.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import islice
from typing import NamedTuple

from double_live_grid import Instruction, State
from double_live_paths import read
from two_column import IDLE, Trial, prescribe, replay, wire
from two_reach_first import batch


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
                        help="stop after this many stages (default: exact two-label row)")
    parser.add_argument("--size", type=int)
    args = parser.parse_args()
    program = (Instruction("decX", 0, 1), Instruction("halt"))
    start = State(0, args.x, 0)
    if args.stages is None:
        trials, ends = pair_schedule(program, start, args.size)
    else:
        trials, ends = schedule(program, start, args.stages, args.size)
    r = replay(trials)
    assert r.column == wire(trials)+"1"*21
    print(f"{len(trials)} trials, {52*len(trials)+1} cells in the finite cut")
    print(f"stage endpoints {ends}")
    print(f"stationary hits {r.hits}")
