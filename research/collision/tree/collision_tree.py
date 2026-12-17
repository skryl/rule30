"""Compile a two-counter table to a bounded Rule 30 stationary alarm."""
from argparse import ArgumentParser
from dataclasses import dataclass, replace

from research.collision.cutoff.collision_cutoff import PULSE, TRIT, due, install
from research.collision.polynomial.collision_polynomial import Term
from research.general.orbits.orbits import first, sample

EQUAL = "dx 1 2,dy 0 3,dy 3 4,ix 3,halt"
BRANCH = "dx 1 3,dy 3 2,halt,ix 3"


def parse(text):
    """DX and DY list the nonzero target first. Labels start at zero."""
    table = []
    arity = {"ix": 1, "iy": 1, "dx": 2, "dy": 2, "halt": 0}
    for clause in text.lower().split(","):
        row = clause.split()
        if not row or arity.get(row[0]) != len(row)-1:
            raise ValueError(f"invalid instruction {clause!r}")
        table.append((row[0], *map(int, row[1:])))
    if any(not 0 <= q < len(table) for inst in table for q in inst[1:]):
        raise ValueError("jump outside the table")
    return tuple(table)


def check(table, k, label):
    if k < 0 or not 0 <= label < len(table):
        raise ValueError("invalid horizon or entry point")


def halted(table, k, label, x, y):
    """Independent reference. Not used to plan or install the row."""
    registers = [x, y]
    for _ in range(k):
        op, *targets = table[label]
        if op == "halt":
            return True
        r = int(op[1] == "y")
        if op[0] == "i":
            registers[r] += 1
            label = targets[0]
        elif registers[r]:
            registers[r] -= 1
            label = targets[0]
        else:
            label = targets[1]
    return table[label][0] == "halt"


@dataclass(frozen=True)
class Stack:
    used: int = 0
    fresh: int = 0
    closed: bool = False

    def literals(self, value):
        return str(int(self.used <= value)) + str(int(not self.closed or value <= self.used))


@dataclass(frozen=True)
class Region:
    x: Stack
    y: Stack
    moving: bool

    def bind(self, x, y):
        return Term(False, self.x.literals(x) + self.y.literals(y) + str(int(self.moving)))


def plan(table, k, label=0, *, known_y_zero=False):
    """Split symbolic ranges, with no access to either initial counter."""
    check(table, k, label)
    stack = [(k, label, Stack(), Stack(closed=known_y_zero))]
    while stack:
        steps, pc, x, y = stack.pop()
        op, *targets = table[pc]
        if not steps or op == "halt":
            yield Region(x, y, op != "halt")
            continue
        use_x = op[1] == "x"
        z = x if use_x else y

        def push(target, adjusted):
            stack.append((steps-1, target, adjusted if use_x else x, y if use_x else adjusted))

        if op[0] == "i":
            push(targets[0], replace(z, fresh=z.fresh+1))
        elif z.fresh:
            push(targets[0], replace(z, fresh=z.fresh-1))
        elif z.closed:
            push(targets[1], z)
        else:
            push(targets[1], replace(z, closed=True))
            push(targets[0], replace(z, used=z.used+1))


def tree(table, k, label, x, y):
    """Literal unpruned variant. Every decrement installs both exits."""
    check(table, k, label)
    stack = [(k, label, 0, 0, "")]
    while stack:
        steps, pc, i, j, guards = stack.pop()
        op, *targets = table[pc]
        if not steps or op == "halt":
            yield Term(False, guards + str(int(op != "halt")))
            continue
        use_x = op[1] == "x"
        if op[0] == "i":
            stack.append((steps-1, targets[0], i-use_x, j-(not use_x), guards))
        else:
            bit = i < x if use_x else j < y
            stack.append((steps-1, targets[1], i, j, guards + str(int(not bit))))
            stack.append((steps-1, targets[0], i+use_x, j+(not use_x), guards + str(int(bit))))


def leaves(table, k, label, x, y, *, unpruned=False):
    if x < 0 or y < 0:
        raise ValueError("negative input")
    if unpruned:
        return tuple(tree(table, k, label, x, y))
    return tuple(region.bind(x, y) for region in plan(table, k, label))


@dataclass(frozen=True)
class Layout:
    leaves: int
    packets: int
    width: int
    deadline: int


def layout(terms):
    count = sum(12 + 5 * len(t.factors) for t in terms)
    base = 216 * count
    return Layout(len(terms), count, 907 + 974*count + 444*(base//20), due(base))


def board(terms, backend="auto"):
    commands = "".join(t.commands() for t in terms)
    return install(216*len(commands), commands, backend)


@dataclass(frozen=True)
class Replay:
    backend: str
    layout: Layout
    factors: tuple
    products: tuple
    exit_tick: int
    alarm: int | None


def replay(table, k, label, x, y, backend="auto", *, unpruned=False):
    """Physical evolution and reference checks on separately prepared inputs."""
    entries = leaves(table, k, label, x, y, unpruned=unpruned)
    sizes = layout(entries)
    row = board(entries, backend)
    if len(row.data) != sizes.width:
        raise AssertionError("incorrect exterior positions")
    engine, hit = first(row, PULSE, sizes.deadline+32, backend, site=12)
    tick, site = 0, row.start+len(row.data)-16
    readings = {(tick, site): TRIT.states[1]}
    products = []
    for entry in entries:
        active = 1
        for b in entry.factors:
            active &= int(b)
            tick += 1080
            site -= 550
            readings[tick, site] = TRIT.states[active]
        products.append(active)
        tick += 2592 + 60*active
        site += -1320 + 60*active
        readings[tick, site] = TRIT.states[1]
    _, raw = sample(row, [(t, j, 16) for t, j in readings], backend)
    for p, v in zip(readings, raw, strict=True):
        if v != readings[p]:
            raise AssertionError((p, v, readings[p]))
    stop = halted(table, k, label, x, y)
    if tick != 216*sizes.packets + 60*(not stop):
        raise AssertionError(("exit mismatch", tick, stop))
    if hit != (sizes.deadline if stop else None):
        raise AssertionError(("stationary detector", hit, stop))
    return Replay(engine, sizes, tuple(t.factors for t in entries), tuple(products), tick, hit)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("steps", type=int)
    cli.add_argument("x", type=int)
    cli.add_argument("y", type=int)
    cli.add_argument("--table", default=BRANCH, help=f"comma-separated instructions, default {BRANCH}")
    cli.add_argument("--entry", type=int, default=0)
    cli.add_argument("--tree", action="store_true", help="retain both exits of every test")
    cli.add_argument("--size", action="store_true", help="inspect the layout and skip physical replay")
    args = cli.parse_args()
    try:
        setup = (parse(args.table), args.steps, args.entry, args.x, args.y)
        if args.size:
            print(layout(leaves(*setup, unpruned=args.tree)))
        else:
            print(replay(*setup, unpruned=args.tree))
    except ValueError as e:
        cli.error(str(e))
