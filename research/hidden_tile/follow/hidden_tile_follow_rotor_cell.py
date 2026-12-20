"""Independently loaded raw data on an idle 34-phase receiver."""

from argparse import ArgumentParser
from functools import cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_phase import effective, layers, pair, tick
from research.hidden_tile.follow.hidden_tile_follow_rotor_gate import (
    alarm, install as masks,
)


SECOND = 0x14C826D4F5892EF950E88AA42FD1650E6B0DBCB7E00C66AF959C27AC4D828B7A6E5BB2363317B21DC18ECABB74604607146D26596FB252D77F2B9341AD390FF95F4E84757A1A49C710CDF807A93B273D87174BF387247DA5B82E3F605EE1791A2E0115A38FDABEDF0F


@cache
def level(d):
    if d not in (0, 1):
        raise ValueError("expected a bit")
    if not d:
        return layers(0)
    out = []
    v = SECOND
    for p in range(34):
        if effective(v) != pair(p+13):
            raise AssertionError("unmatched waiting clock")
        out.append(v)
        v = tick(v | pair(p) << 837) % (1 << 837)
    if v != SECOND:
        raise AssertionError("no clock return")
    return out


def install(f, g, d):
    x = masks(f, g)
    return Row(f"{level(d)[24]:0837b}"[::-1]+x.data[837:], 0, x.left, x.right)


def replay(f, g, d, *, backend="auto", diagnostic=False):
    x = install(f, g, d)
    engine, hit = alarm(x, 31172+11940*max(0, len(f)-1), backend)
    if hit is None:
        return engine, None, ()
    t = 6323+3060*((hit[0]-31172)//11940)
    first = (t, t+472)
    second = (t+109, t+109+345)
    trace = [(*first, 1), (*second, 1)]
    _, (old, new) = sample(x, trace, engine)
    tests = []
    if diagnostic:
        for u in ("0", "1"):
            change = [first] if u != old else []
            _, (a,) = sample(x, [trace[1]], engine, flips=change)
            for w in ("0", "1"):
                edits = change+([second] if a != w else [])
                _, altered = alarm(x, hit[0], engine, flips=edits)
                tests.append((u, a, w, altered))
    return engine, (t, old, new, hit), tuple(tests)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("f")
    p.add_argument("g")
    p.add_argument("data", type=int, choices=(0, 1))
    p.add_argument("--diagnostic", action="store_true")
    args = p.parse_args()
    print(replay(args.f, args.g, args.data, diagnostic=args.diagnostic))
