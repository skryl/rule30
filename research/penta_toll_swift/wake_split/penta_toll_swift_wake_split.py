"""Stored sum, carry and zero test on the western edge of a gate array."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.counter.fanout import advance
from research.penta_toll_swift.wake_ruler.penta_toll_swift_wake_ruler import seed


def west(gates):
    """Shift the origin from the eastern edge to the westernmost black cell."""
    row = seed(gates)
    if not gates or gates[-1][-1] != "0":
        raise ValueError("the final gate must have a zero target")
    return int(row.data[::-1], 2) >> 1


def mode(gates):
    return int(gates[-2][2]) if len(gates) > 1 else 0


def prefix(start, width, ticks):
    """Read exactly the closed western prefix through the last requested tick."""
    if width < 1 or ticks < 0:
        raise ValueError("expected positive width and nonnegative duration")
    mask = (1 << width)-1
    state = start & mask
    for _ in range(ticks+1):
        yield state
        state = advance(state, mask)


def bit(state, j):
    return (state >> j) & 1


class Reading(NamedTuple):
    tick: int
    low: int
    carry: int
    guard: int
    total: int
    nonzero: int
    zero: int


def adder(gates, repeats=3):
    if repeats < 1:
        raise ValueError("expected a positive repeat count")
    rows = list(prefix(west(gates), 30, 36+8*repeats))
    assert rows[36] == rows[44]
    for t in range(36, 36+8*repeats, 8):
        x = rows[t]
        yield Reading(t, bit(x, 3), bit(x, 27), bit(x, 28), bit(x, 29),
                      bit(rows[t+1], 29), bit(rows[t+2], 29))


class Clock(NamedTuple):
    delay: int
    site: int
    tick: int
    trace: int


def locate(gates, level):
    """Numerical certificate search for four small taps and the fifth, at delay 16.

    Start with a finite width and check that the first differing ray at
    t and t+p is the same as the one at t+p and t+2p. Earlier rays must
    match, and the entire prefix through this ray must repeat at t+2p.
    """
    if level not in range(5):
        raise ValueError("this replay covers delays 1 through 16")
    width, t = ((8, 8), (16, 32), (64, 128), (512, 1024), (90000, 120000))[level]
    p = 1 << level
    rows = [x for n, x in enumerate(prefix(west(gates), width, t+2*p)) if n >= t]
    v = rows[0] ^ rows[p]
    if not v:
        raise ValueError("no tap at this width")
    j = (v & -v).bit_length()-1
    if (rows[0] ^ rows[-1]) & ((1 << (j+1))-1):
        raise ValueError("prefix has not settled at this date")
    if j < 1 or any(bit(x, j-1) for x in rows):
        raise ValueError("the predecessor must be zero")
    trace = sum(bit(x, j) << n for n, x in enumerate(rows[:-1]))
    return Clock(p, j, t, trace)


def writes(left, right, level):
    """Fresh disagreements at two actual storage sites, after both have settled."""
    a, b = locate(left, level), locate(right, level)
    i, j, s, p = a.site, b.site, max(a.tick, b.tick), a.delay
    left_rows = prefix(west(left), i+1, s+p)
    right_rows = prefix(west(right), j+1, s+p)
    for t, (x, y) in enumerate(zip(left_rows, right_rows)):
        if s <= t < s+p and bit(x, i) == bit(y, j) and bit(x, i-2) != bit(y, j-2):
            assert bit(x, i-1) == bit(y, j-1) == 0
            yield t, bit(x, i), bit(x, i-2), bit(y, j-2)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("gates", nargs="*", help="ABC triples in order from east to west")
    parser.add_argument("--delay-16", action="store_true", help="also measure the fifth tap")
    args = parser.parse_args()
    gates = args.gates or ["110"]
    results = list(adder(gates))
    print("eastern target", mode(gates))
    print("tick   J3   J27 J28 J29   nonzero zero")
    for t, j3, carry, guard, total, nz, zero in results:
        print(f"{t:4d}   {j3:2d}    {carry}   {guard}   {total}       {nz}     {zero}")
    print("delay coordinate tick trace")
    for level in range(5 if args.delay_16 else 4):
        print(*locate(gates, level))
    if not args.gates:
        print("fresh writes on 010 and 110 at delay 8")
        print("tick old left_input right_input")
        for write in writes(["010"], ["110"], 3):
            print(*write)


if __name__ == "__main__":
    main()
