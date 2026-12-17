"""A self-timed Pent reader for every label, head and first drained packet."""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay.badge.double_relay_badge import CYCLE
from research.double_relay.renew.double_relay_renew import BOTH, cycle
from research.double_tape_pent.overview.double_tape_pent import install as seed, table, tape
from research.double_tape_pent.flash.double_tape_pent_flash import Installation
from research.general.orbits.orbits import sample

IDENTITY = tuple(range(5))
ROWS = tuple(tuple(map(int, "0"+s)) for s in (
    "4321", "4312", "2341", "3421",
    "4123", "2143", "2143", "3412",
    "2341", "2143", "3421", "3412",
    "3421", "3412", "3412", "3142"))
ONE = {(1, 3), (2, 1), (2, 4), (3, 4), (4, 2)}
GUARD = (101, 202, 303, 404, 429, 438, 466)


def label(m, q):
    if m in (3, 7, 8, 9):
        return (0, 3, 4, 1, 2)[q]
    if m in (5, 14):
        return (0, 1, 2, 4, 3)[q]
    if m in (10, 11):
        return (0, 1, 3, 2, 4)[q]
    return q


def instructions(m, move, following):
    row = ROWS[m]
    return (IDENTITY, row,
            tuple(label(following, move[label(m, row.index(y))]) for y in IDENTITY))


def program(count, book=CYCLE):
    return tuple((book.mask(i), (0,)+book.moves[i % len(book.moves)]) for i in range(count+1))


def renew(initial, later, count, route=BOTH):
    if len(initial) != len(later):
        raise ValueError("older words must have equal length")
    a, b = cycle(initial, route), cycle(later, route)
    return (a+b*(count//len(b)+1))[:count+1]


@lru_cache(maxsize=4)
def _tape(plan, backend):
    commands = [table(IDENTITY)]
    for (m, move), (next_m, _) in zip(plan, plan[1:]):
        commands.extend(map(table, instructions(m, move, next_m)))
    return tape(commands, backend)


def install(plan, q, *, backend="auto"):
    if q not in IDENTITY or len(plan) < 2:
        raise ValueError("expected one of five labels and a positive step count")
    return Installation(seed(_tape(plan, backend), label(plan[0][0], q)), 10, 3*(len(plan)-1))


def rises(samples):
    """At -535 use two pairs of samples at distance 101 each."""
    ring = bytearray(1854)
    n = len(ring)
    for t, bit in enumerate(samples):
        if bit not in ("0", "1"):
            raise ValueError("expected binary samples")
        ring[t % n] = bit == "1"
        if (t >= 1853 and bit == "1" and not ring[(t-101) % n]
                and ring[(t-1752) % n] and not ring[(t-1853) % n]):
            yield t


def labels(samples):
    """At -500 emit (tick, quick label, ordinary label) on any match."""
    n = 4873
    ring = bytearray(n)

    def test(edge, start):
        if not ring[edge % n] or any(ring[(edge-d) % n] for d in GUARD):
            return None
        for q in range(5):
            u = start+(4-q)*101
            if not ring[u % n]:
                return q if ring[(u+101) % n] else None
        return None

    for t, bit in enumerate(samples):
        if bit not in ("0", "1"):
            raise ValueError("expected binary samples")
        ring[t % n] = bit == "1"
        quick = test(t-2199, t-505) if t >= 2665 else None
        normal = test(t, t-4872) if t >= 4872 else None
        if quick is not None or normal is not None:
            yield t, quick, normal


def signals(samples):
    """Yield (tick, bit) for each live head and (tick, None) for each quick zero."""
    past, times = {}, deque()
    for t, y, z in labels(samples):
        while times and times[0] < t-8765:
            del past[times.popleft()]
        if y == 0:
            yield t, None
        elif y is not None:
            x = past.get(t-8765)
            if x and x == past.get(t-2199) and y != x:
                yield t, int((x, y) in ONE)
        if z is not None:
            times.append(t)
            past[t] = z


@dataclass(frozen=True)
class Trace:
    heads: tuple
    empty: tuple
    raw: tuple


def observe(part, *, flip=None, backend="auto"):
    windows = ((t, j, 1) for t in range(part.end) for j in (-535, -500))
    data = sample(part.row, windows, backend, flip=flip)[1]
    hits = tuple(signals(data[1::2]))
    return Trace(tuple((t, b) for t, b in hits if b is not None),
                 tuple(t for t, b in hits if b is None), tuple(rises(data[::2])))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--steps", type=int, default=8)
    args = cli.parse_args()
    if args.steps <= 0:
        cli.error("expected a positive step count")
    plan = program(args.steps)
    for q, word in enumerate(CYCLE.words[0], 1):
        trace = observe(install(plan, q))
        print(word, "heads", "".join(str(b) for t, b in trace.heads),
              "first at -535", next(iter(trace.raw), None),
              "first at -500", next(iter(trace.empty), None))
