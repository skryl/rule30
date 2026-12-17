"""Replay the common-orbit Dilation family.

The generated clock and the full stationary 11-cycle are Lean results.
Here we execute the actual source and the exact integer installation
formulas. Only the all-high reference uses a prepared command date.
"""
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.watch_head_canal.bars.watch_head_canal_bars import (
    Bits, D, PERIOD, Schedule, Z, bars, entry, first_mark, negative, plan as bars_plan, raw,
)


def fields(xs: Bits) -> tuple[Bits, Bits]:
    """Control prefix and trailing neutral frames, separated by the grid."""
    if set(xs)-{0, 1}:
        raise ValueError("Expected binary mode bits.")
    tiles = (Z[0]+D+D, bars((1,)))
    return tuple(y for x in xs for y in tiles[x]*5), Z[0]*(5*xs.count(0))


def tape(xs: Bits, grid: Bits) -> Bits:
    lead, spare = fields(xs)
    return lead+grid+spare


def read(b: int, v: Bits) -> Bits:
    """Recover self-delimiting flags before inspecting the grid."""
    i, xs = 0, []
    for _ in range(b):
        x = v[i+7]
        xs.append(x)
        i += 280 if x else 210
    return tuple(xs)


def launch(w: Bits) -> int:
    return entry(w) if w else 1


def delta(n: int, xs: Bits) -> int:
    """Forward displacement in reference periods, using syntax only."""
    if n < 0:
        raise ValueError("Expected a nonnegative scale.")
    lead, spare = fields(xs)
    size = 280*len(xs)+14*(23*(n+1)**3+2)
    translated = (launch(lead) << (3*len(spare))) + ((launch(spare)-1) << (3*size))
    return translated-launch(bars((1,)*(5*len(xs))))


@lru_cache(maxsize=3)
def reference(n: int, b: int) -> Schedule:
    """The only prepared schedule used by the entire b-mode family."""
    return bars_plan(n, (1,)*(5*b))


@dataclass(frozen=True, repr=False)
class ScheduleAt:
    command: int
    period: int
    contact: int
    stamp: int
    point: int
    shift: int


def plan(n: int, xs: Bits) -> ScheduleAt:
    shift = PERIOD*delta(n, xs)
    ref = reference(n, len(xs))
    k = xs.count(0)
    return ScheduleAt(ref.command-70*k, PERIOD << (210*k), ref.contact-shift,
                      ref.stamp-shift, ref.point, shift)


def decode(n: int, b: int, stamp: int) -> Bits:
    """Arithmetic inverse for the first missing high at the stationary cell."""
    diff = reference(n, b).stamp-stamp
    if diff < 0 or diff % PERIOD:
        raise ValueError("Invalid shift for this scale.")
    canonical = bars((1,)*(5*b))+raw(n)
    rank = entry(canonical) + diff//PERIOD
    digits = rank//(rank & -rank)-1
    word = tuple((digits >> (3*j+1)) & 1 for j in range(len(canonical)))
    return read(b, word)


def verify(n: int, b: int) -> None:
    """Check all flag choices and all grid faults by actual source iteration."""
    ref = reference(n, b)
    canonical = bars((1,)*(5*b))
    dates, commands = set(), set()
    for xs in product((0, 1), repeat=b):
        v = tape(xs, raw(n))
        a = plan(n, xs)
        assert read(b, v) == decode(n, b, a.stamp) == xs
        assert a.shift >= 0 and a.shift % 11 == 0
        assert a.stamp-a.contact == ref.stamp-ref.contact and a.contact > 0
        assert first_mark(v) == (a.command, ref.payload)
        assert a.period*((entry(ref.payload) << (3*a.command))-entry(v)) == a.contact
        assert (a.period << (3*a.command+1)) == (PERIOD << (3*ref.command+1))
        assert a.point == ref.point
        grids = [raw(n, i, z) for i in range(n) for z in (0, 1)]
        grids.extend(raw(n, i if i<n else None, opened=True) for i in range(n+1))
        for grid in grids:
            w = tape(xs, grid)
            assert len(w) == len(v)
            assert entry(canonical+grid)*PERIOD+a.shift == a.period*entry(w)
            assert negative(w, 5*b) > 0
        dates.add(a.stamp)
        commands.add(a.command)
    assert len(dates) == 1 << b and len(commands) == b+1


if __name__ == "__main__":
    n, b = 1, 2
    verify(n, b)
    for flags in product((0, 1), repeat=b):
        a = plan(n, flags)
        print(flags, "command", a.command, "rate exponent", a.period.bit_length()-1,
              "shift bits", a.shift.bit_length(), "contact bits", a.contact.bit_length(),
              "loss bits", a.stamp.bit_length(), "decoded", decode(n, b, a.stamp))
