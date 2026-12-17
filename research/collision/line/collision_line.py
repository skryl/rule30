"""One unary threshold per selector, and a period-17 physical halt indicator."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.collision.cutoff.collision_cutoff import PACKETS
from research.collision.tree.collision_tree import halted, parse, plan
from research.double_relay.bobbin_universal.double_relay_bobbin_universal import ENTRY, PROGRAM
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.general.trit_latch.trit_latch import PATTERN, TRIT, left, temporal_columns
from research.general.weighted.weighted import reference

OP = {"incX": "ix", "incY": "iy", "decX": "dx", "decY": "dy", "halt": "halt"}
UNIVERSAL = tuple((OP[op], *exits) for op, *exits in PROGRAM)
CLOCK = tuple((0xe659b0 >> (2*i)) & 3 for i in range(12))
EXAMPLE = "dx 1 3,dx 3 2,halt,ix 3"


def layout(table, k, pc):
    entries = tuple(plan(table, k, pc, known_y_zero=True))
    if len(entries) > k+1 or [e.x.used for e in entries] != list(reversed(range(len(entries)))):
        raise AssertionError("unordered thresholds")
    return entries


def commands(regions, x):
    if x < 0:
        raise ValueError("negative input")
    queries = []
    for e in regions:
        token = "M" if x >= e.x.used else "B"
        queries.append(token+"B" if e.moving else "B"+token)
    return "".join(queries)+"ABA"


@lru_cache(maxsize=4)
def controller(ticks, width, backend):
    return preload(left(0, width)[:width][::-1], ticks, CLOCK, backend)


def board(code, backend="auto", *, cone_only=None):
    """By default build the entire finite patch between the 816- and 1-site tails."""
    ticks = 216*len(code)
    width = 3320 + 143*ticks if cone_only is None else cone_only
    ctrl = controller(ticks, width, backend)
    body = "".join(PACKETS[c] for c in reversed(code)) + TRIT.states[0]
    return Row(ctrl+body, 1-ticks-width, temporal_columns()[1], "0")


@dataclass(frozen=True)
class Replay:
    backend: str
    packets: int
    full_width: int
    threshold: int
    states: tuple
    hits: tuple


def replay(table, k, pc, x, backend="auto", *, periods=5, full=False):
    if periods < 0:
        raise ValueError("negative observation period")
    regions = layout(table, k, pc)
    code = commands(regions, x)
    ticks = 216*len(code)
    end = ticks+21+17*periods
    row = board(code, backend, cone_only=None if full else end+7-ticks)
    size = 3336+31214*len(code)
    if full and len(row.data) != size:
        raise AssertionError("incorrect finite patch length")
    points = [(t, -6, 8) for t in range(end+1)]
    points.extend((216*i, 1+110*(len(code)-i), 16) for i in range(len(code)+1))
    points.sort()
    engine, values = sample(row, points, backend)
    state = 0
    hits, states = [], []
    for (t, j, width), raw in zip(points, values, strict=True):
        if width == 8:
            if raw == PATTERN:
                hits.append(t)
        else:
            if t:
                state = reference(code[t//216-1], state)[0]
            if raw != TRIT.states[state]:
                raise AssertionError((t, j, state, raw))
            states.append(state)
    expected = list(range(ticks+21, end+1, 17)) if halted(table, k, pc, x, 0) else []
    if hits != expected:
        raise AssertionError((hits, expected))
    return Replay(engine, len(code), size, len(regions)-1, tuple(states), tuple(hits))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("steps", type=int)
    cli.add_argument("x", type=int)
    cli.add_argument("--table", default=EXAMPLE)
    cli.add_argument("--entry", type=int, default=0)
    cli.add_argument("--interpreter", action="store_true", help="run the 719-label table on literal X")
    cli.add_argument("--full", action="store_true", help="construct the entire western controller")
    args = cli.parse_args()
    try:
        table, pc = (UNIVERSAL, ENTRY) if args.interpreter else (parse(args.table), args.entry)
        print(replay(table, args.steps, pc, args.x, full=args.full))
    except ValueError as e:
        cli.error(str(e))
