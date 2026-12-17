"""A stationary zero test for signed sums of Boolean products in Rule 30."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.collision.cutoff.collision_cutoff import PULSE, TRIT, due, install
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import binary


@dataclass(frozen=True)
class Term:
    negative: bool
    factors: str

    def __post_init__(self):
        binary(self.factors)

    def __mul__(self, other):
        return Term(self.negative ^ other.negative, self.factors + other.factors)

    def commands(self):
        body = "".join("MAAAB" if b == "1" else "MAMAB" for b in self.factors)
        close = "MBNANANANANM" if self.negative else "MPBPBPBPBPAM"
        return body + close


def material(u, v):
    """One positive term per bit of u, one negative term per bit of v."""
    return [Term(False, b) for b in binary(u)] + [Term(True, b) for b in binary(v)]


def square(poly):
    return [a * b for a in poly for b in poly]


def program(poly):
    return "".join(t.commands() for t in square(poly))


def board(poly, backend="auto"):
    commands = program(poly)
    return install(216 * len(commands), commands, backend)


def counter_run(x, y):
    """Trace the actual two-counter table until halt or entry into its growing loop."""
    if x < 0 or y < 0:
        raise ValueError("expected natural counters")
    pc = 0
    while pc < 3:
        yield pc, x, y
        if pc == 0:
            pc = 1 if x else 2
            x -= int(x > 0)
        else:
            pc = (0 if y else 3) if pc == 1 else (3 if y else 4)
            y -= int(y > 0)
    yield pc, x, y


@dataclass(frozen=True)
class Replay:
    backend: str
    cells: int
    packets: int
    products: tuple
    exit_tick: int
    alarm: int | None


def replay(poly, backend="auto", *, margin=32):
    """Verify all register boundaries and the first hit of the fixed pattern.

    Expected products and times below are diagnostics only. The row has already
    been installed when they are calculated.
    """
    if margin < 0:
        raise ValueError("negative detector margin")
    row = board(poly, backend)
    count = len(program(poly))
    base = 216 * count
    end = due(base)
    engine, hit = first(row, PULSE, end + margin, backend, site=12)
    tick = 0
    site = row.start + len(row.data) - 16
    wanted = {(tick, site): TRIT.states[1]}
    products = []
    for term in square(poly):
        active = 1
        for bit in term.factors:
            active &= int(bit)
            tick += 1080
            site -= 550
            wanted[tick, site] = TRIT.states[active]
        products.append(-active if term.negative else active)
        tick += 2592 + 60 * products[-1]
        site += -1320 + 60 * products[-1]
        wanted[tick, site] = TRIT.states[1]
    _, values = sample(row, [(t, j, 16) for t, j in wanted], backend)
    for key, actual in zip(wanted, values, strict=True):
        if actual != wanted[key]:
            raise AssertionError((key, wanted[key], actual))
    score = sum((-1 if t.negative else 1) for t in poly if "0" not in t.factors)
    if tick != base + 60 * score**2 or hit != (end if score == 0 else None):
        raise AssertionError((tick, hit, score, base, end))
    return Replay(engine, len(row.data), count, tuple(products), tick, hit)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("u", help="positive bit string, try 10")
    cli.add_argument("v", help="negative bit string, try 1")
    args = cli.parse_args()
    result = replay(material(args.u, args.v))
    path = list(counter_run(args.u.count("1"), args.v.count("1")))
    if (path[-1][0] == 4) != (result.alarm is not None):
        raise AssertionError(("counter mismatch", path))
    print("counter states", path)
    print(result)
