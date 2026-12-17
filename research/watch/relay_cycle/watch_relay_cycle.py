"""Replay an infinite cyclic program from one fixed left half-row."""

import argparse
from dataclasses import dataclass

from research.watch.fifteen.watch_fifteen import BLOCK, count, pack
from research.watch.relay.watch_relay import Layout, Visit, data, outward, pulses
from research.general.watched.watched import locked, number


def word(bits):
    return int(bits[::-1].translate(bytes.maketrans(b"\0\1", b"01")), 2)


def stream(stages):
    """Solve all stage rail equations together, one column at a time."""
    if not stages:
        raise ValueError("need a nonempty cycle")
    Layout.for_program(stages, "", None)
    state = []
    for d, m in stages:
        width = 15*d+5
        payload = word(outward(pack(d, 16*(1-m)), width))
        commands = pulses(d)
        state.append((payload, word(commands), 0, width-1, len(commands)-1))
    while True:
        yield state[0][0] & 1
        following = []
        for i, (prefix, current, right, position, top) in enumerate(state):
            bit = state[(i+1) % len(state)][0] & 1
            nxt = current >> 1 | bit << top
            delayed = (prefix >> 1) | (current & 1) << position
            following.append((delayed, nxt ^ (current | right), current, position, top))
        state = following


def rail(stages, size):
    if size < 0:
        raise ValueError("negative size")
    bits = stream(stages)
    return bytes(next(bits) for _ in range(size))


@dataclass(frozen=True)
class Trace:
    visits: tuple
    last_tick: int
    site: int
    result: int


def replay(stages, rounds, *, value=1, extra=0, change=None):
    """Take a finite observation of the same infinite orbit for all round counts."""
    stages = tuple(stages)
    if rounds < 1 or not stages or value not in (0, 1):
        raise ValueError("use a nonempty cycle, a positive round count and an input bit")
    if change is not None and not 0 <= change < rounds*len(stages):
        raise ValueError("change is outside the requested replay")
    _, literal, q = data(value, extra)
    layout = Layout.for_program(stages, "", None)
    tmax = rounds*layout.elapsed
    leftmost = -rounds*sum(15*d+5 for d, _ in stages)
    margin = tmax-leftmost+1
    left = rail(stages, margin)
    row = word(left[::-1]) | literal << margin
    t, x = 0, 0
    visits = []
    for d, m in stages*rounds:
        start = t
        y = x-15*d-5
        raw = row >> (margin+x)
        assert not raw & 1 and locked(raw >> 1) and raw >> 1 & 1 == q
        assert row >> (margin+x-1) & 1 == 1-m
        assert row >> (margin+y) == pack(d, 16*(1-m)+32*raw)
        changed = len(visits) == change
        if changed:
            if not (q == m == 1):
                raise ValueError("the diagnostic needs a live one and a true command")
            row ^= 1 << (margin+x+1)
        old = q ^ changed
        q = 1 - (old & m)
        for bit in pulses(d):
            assert row >> (margin+y-1) & 1 == bit
            row = (row << 1) ^ (row | row >> 1)
            t += 1
            if t == start+36*d:
                z = row >> (margin+y)
                remaining = count(z)
                assert remaining == 0 if q else remaining >= 2
                if changed:
                    assert z % (1 << 20) == 0xE1BCC
                else:
                    assert z >> 2 & 1 == old & m and z >> 4 & 1 == q
        visits.append(Visit(start, x+2, old, m, d, remaining, q))
        x = y
        raw = row >> (margin+x)
        assert not raw & 1 and locked(raw >> 1) and raw >> 1 & 1 == q
    assert t == tmax and x == leftmost
    return Trace(tuple(visits), t, x+2, q)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stages", nargs="+", metavar="DEPTH,BIT")
    p.add_argument("--rounds", type=int, default=4)
    p.add_argument("--bit", type=int, default=1)
    p.add_argument("--extra", type=number, default=0)
    p.add_argument("--change", type=int, help="number of the stage to change, starting at zero")
    args = p.parse_args()
    stages = [tuple(map(int, s.split(","))) for s in args.stages]
    trace = replay(stages, args.rounds, value=args.bit, extra=args.extra, change=args.change)
    for v in trace.visits:
        print(f"tick {v.tick}, site {v.site}, NAND {v.old} {v.command}, "
              f"{v.remaining} of {v.depth} blocks at {v.tick+36*v.depth}, result {v.new}")
    print(f"tick {trace.last_tick}, site {trace.site}, register {trace.result}")


if __name__ == "__main__":
    main()
