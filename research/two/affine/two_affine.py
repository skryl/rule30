"""Synthesize the guard and dispatch for a repeating affine two-counter layout."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.double.live_grid.double_live_grid import Instruction, State
from research.double_tape.three_end.double_tape_three_end import load, mount
from research.double_tape.three_pair.double_tape_three_pair import Line, clear, command, scan

GRID = tuple(product(range(3), repeat=2))


def natural(*xs):
    if any(type(x) is not int or x < 0 for x in xs):
        raise ValueError("expected natural numbers")


@dataclass(frozen=True)
class Form:
    base: int
    x: int
    y: int

    def __post_init__(self):
        natural(self.base, self.x, self.y)

    def read(self, a, b):
        return self.base + self.x*a + self.y*b


@dataclass(frozen=True)
class Frame:
    pc: int
    x: Form = Form(0, 1, 0)
    y: Form = Form(0, 0, 1)

    def read(self, a, b):
        return State(self.pc, self.x.read(a, b), self.y.read(a, b))


@dataclass(frozen=True)
class Update:
    base: int
    jump: int
    rate: int

    def __post_init__(self):
        natural(self.base, self.jump, self.rate)

    def run(self, n):
        return self.base + (self.jump + self.rate*(n-1) if n else 0)


KEEP = Update(0, 1, 1)
DEBIT = Update(0, 0, 1)


@dataclass(frozen=True)
class Shape:
    frames: tuple[Frame, Frame]
    ux: Update = KEEP
    uy: Update = KEEP

    def move(self, a, b):
        return self.ux.run(a), self.uy.run(b)


def slot(q, a, b):
    """Same order as PairTest.Fan, with the zero-A case first."""
    return 4*int(a > 0) + 2*int(b > 0) + q


@dataclass(frozen=True)
class Phase:
    shape: Shape
    enabled: tuple[bool, ...]
    exits: tuple[int, ...]

    def __post_init__(self):
        if len(self.enabled) != 8 or any(type(v) is not bool for v in self.enabled):
            raise ValueError("expected an enable bit for each live slot")
        if len(self.exits) != 8 or any(type(v) is not int or v not in range(3)
                                      for v in self.exits):
            raise ValueError("expected eight exit trits")

    def allowed(self, q, a, b):
        return q in (0, 1) and self.enabled[slot(q, a, b)]


def _validate(program, shapes):
    if not program or not shapes:
        raise ValueError("expected a program and a nonempty schedule")
    for op, yes, no in program:
        if op not in ("incX", "incY", "decX", "decY", "halt"):
            raise ValueError(f"unknown instruction {op}")
        natural(yes, no)
        if max(yes, no) >= len(program):
            raise ValueError("destination outside program")
    for shape in shapes:
        if len(shape.frames) != 2:
            raise ValueError("expected two frames per phase")
        for view in shape.frames:
            natural(view.pc)
            if view.pc >= len(program):
                raise ValueError("frame label outside program")


def test(program, plan, i, q, a, b):
    """Check one enabled representation against one ordinary instruction."""
    p, r = plan[i], plan[(i+1) % len(plan)]
    if not p.allowed(q, a, b):
        return True
    c = p.shape.frames[q].read(a, b)
    if program[c.pc].kind == "halt":
        return False
    out = c.step(program)
    dest = p.exits[slot(q, a, b)]
    if dest == 2:
        return program[out.pc].kind == "halt"
    x, y = p.shape.move(a, b)
    return r.allowed(dest, x, y) and r.shape.frames[dest].read(x, y) == out


def check(program, plan):
    """Return the first invalid (phase, trit, A, B) or None for a proof grid."""
    _validate(program, [p.shape for p in plan])
    for i, q in product(range(len(plan)), range(2)):
        for a, b in GRID:
            if not test(program, plan, i, q, a, b):
                return i, q, a, b
    return None


def synthesize(program, shapes):
    """Greatest guard closed under a common exit for each pair of input signs.

    For a fixed schedule and fixed frames, every valid guard is a subset
    of the result. An empty guard can be valid. Check the desired entry.
    """
    _validate(program, shapes)
    nodes = tuple(product(range(len(shapes)), range(8)))
    viable = {node: {0: set(), 1: set(), 2: set()} for node in nodes}
    for i, p in enumerate(shapes):
        j = (i+1) % len(shapes)
        for q, view in enumerate(p.frames):
            for a, b in GRID:
                options = viable[i, slot(q, a, b)]
                c = view.read(a, b)
                if program[c.pc].kind == "halt":
                    options.clear()
                    continue
                out = c.step(program)
                x, y = p.move(a, b)
                for dest in tuple(options):
                    if dest == 2:
                        if program[out.pc].kind != "halt":
                            del options[dest]
                    elif out != shapes[j].frames[dest].read(x, y):
                        del options[dest]
                    else:
                        options[dest].add((j, slot(dest, x, y)))
    live = set(nodes)
    while True:
        targets = {node: min((d for d, deps in viable[node].items() if deps <= live),
                             default=None) for node in live}
        keep = {node for node, d in targets.items() if d is not None}
        if keep == live:
            break
        live = keep
    result = tuple(Phase(p, tuple((i, s) in live for s in range(8)),
                         tuple(targets.get((i, s), s % 2) for s in range(8)))
                   for i, p in enumerate(shapes))
    if (bad := check(program, result)) is not None:
        raise AssertionError(("invalid synthesized transition", bad))
    return result


def keys(plan, a, b):
    """No trit, decoded configuration, source step or halt date is consulted."""
    natural(a, b)
    if not plan:
        raise ValueError("empty schedule")
    for i in range((max(a, b)+3)*len(plan)):
        p = plan[i % len(plan)]
        # Only the dispatch table is used by the three-map factorization.
        yield from command(Line(False, False, (False, False), p.exits), a > 0, b > 0)
        a, b = p.shape.move(a, b)
    yield from (1, 1, 2, 2)


def install(program, plan, a, b, q, backend="auto"):
    natural(a, b, q)
    if (bad := check(program, plan)) is not None:
        raise ValueError(f"invalid transition at {bad}")
    if not plan[0].allowed(q, a, b):
        raise ValueError("disabled initial frame")
    return mount(load(tuple(keys(plan, a, b)), backend), q)


CHOICE = (
    Instruction("incY", 2), Instruction("incY", 3),
    Instruction("incY", 4), Instruction("decY", 5, 5),
    Instruction("decY", 6, 6), Instruction("decY", 12, 7),
    Instruction("decY", 8, 8), Instruction("decY", 9, 9),
    Instruction("decY", 10, 10), Instruction("decY", 10, 11),
    Instruction("decX", 0, 1), Instruction("decX", 0, 0),
    Instruction("halt"),
)

OFFSETS = ((0, 0), (1, 1), (2, 0), (1, 0), (0, 0), (0, 0))
SHAPES = tuple(Shape(tuple(Frame(2*j+q, y=Form(k, 0, 1)) for q, k in enumerate(pair)),
                     DEBIT if j == 5 else KEEP, DEBIT if j == 4 else KEEP)
               for j, pair in enumerate(OFFSETS))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--replay", action="store_true", help="run both full physical cones")
    args = parser.parse_args()
    plan = synthesize(CHOICE, SHAPES)
    for j, p in enumerate(plan):
        print(j, "".join(str(e) if v else "-" for v, e in zip(p.enabled, p.exits)))
    x, y = args.x, args.y
    natural(x, y)
    n = (max(x, y)+3)*len(plan)
    print(f"{n} instructions, {16662 + 95243*n} sites")
    if args.replay:
        row = install(CHOICE, plan, x, y, 1)
        for q, seed in ((1, row), (0, clear(row))):
            states, hits = scan(seed, n)
            print(f"trit {q}, first hit {hits[0] if hits else 'never'}")
            print("".join(map(str, states)))


if __name__ == "__main__":
    main()
