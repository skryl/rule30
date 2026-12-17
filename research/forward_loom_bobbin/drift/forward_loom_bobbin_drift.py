"""Cubic phase scheduling with an arbitrary Bobbin output word.

Delay a passive marker at constant phase four. Every three sweeps
it gains a one. The activation sweep converts those ones to threes.
The final sweep uses their number as a cursor offset.
"""
from argparse import ArgumentParser
from functools import cache

from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive

HIGH = (4, 4, 4, 4)
PULSE = (4, 3, 4, 3)


def bead(t):
    """The one-letter preimage of a drifting zero after t sweeps."""
    return (0, 2, 4)[t % 3], (t+1)//3


def encode(t, target):
    """Wait t sweeps, read at phase 1, then finish at phase 4."""
    marker, drift = bead(t)
    word = []
    p = 4
    for r in target:
        q = (r-2) % 5
        word.extend((1,)*((q-p-drift) % 5))
        word.append(marker)
        p = q
    word.extend((1,)*((4-p) % 5))
    return tuple(word)


@cache
def guard(n, k):
    """Deliver k threes at the end of 2n sweeps at phase four."""
    if n == 0:
        return (3,)*k
    j = n//2
    return delay(j, guard(n-1-j, k))


def delay(j, target):
    """Hold an arbitrary target for 2(j+1) sweeps."""
    return guard(j, 2)+encode(2*j, target)+guard(j, 3)


def single(target):
    word = []
    for r in target:
        word.extend((3,)*((r-4) % 5))
        word.append(0)
        word.extend((3,)*((4-r) % 5))
    return tuple(word)


def deposit(t, target):
    if t % 2:
        target = single(target)
    return delay(t//2-1, target) if t >= 2 else target


def control(s, outward=False):
    """Map s to all fours, or the reverse, with empty descendants."""
    if not s:
        return ()
    if len(s) <= 2:
        def move(r):
            return ((r-4) if outward else (4-r)) % 5

        now = (3,)*move(s[0])
        if len(s) == 1:
            return now
        later = (3,)*4+(0,)*move(s[1])+(3,)
        return later+now if outward else now+later
    j = (len(s)+3)//4
    prefix = control(s[:2*j], outward)
    suffix = delay(j-1, control(s[2*j:], outward))
    return suffix+prefix if outward else prefix+suffix


def convert(s, t, target):
    if len(s) != len(t):
        raise ValueError("phase histories must have equal length")
    return control(s)+deposit(len(s), target)+control(t, True)


def parallel(n, lanes):
    """Lay out each operand once between two phase-only controls."""
    stock = []
    for phases, data, exits in lanes:
        if len(phases) != n or len(exits) != n:
            raise ValueError("all histories must have length n")
        stock.extend(control(phases, True))
        stock.extend(data)
        stock.extend(control(exits))
    return tuple(stock)


def spool(n):
    if n < 0:
        raise ValueError("expected nonnegative rounds")
    return control(PULSE*n)


def literal(n, left=(), right=()):
    """Run all five binary appendants, checking each whole-round state."""
    from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan
    from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import CORE, encode as install, step

    if not set(left) <= {0, 1, 2, 4} or not set(right) <= {0, 1, 4}:
        raise ValueError("invalid operand alphabet")
    reserve = spool(n)
    t, w = 0, install(left+CORE+right+reserve)
    for _ in range(2):
        t, w = step(t, w)
    for i in range(n+1):
        if scan(t, w) != (4, left+CORE+right+reserve):
            raise AssertionError(f"wrong binary state at round {i}")
        if i == n:
            break
        for _ in range(4):
            t, w = step(t, w)
        left = drive(HIGH, left)[1]+(4, 2)
        right = (0,)+drive(PULSE, right)[1]
        reserve = drive(PULSE, reserve)[1]
    if reserve:
        raise AssertionError("reserve did not disappear")
    return t, left, right


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("rounds", nargs="*", type=int, default=[1, 2, 4, 8, 16])
    parser.add_argument("--literal", action="store_true",
                        help="also materialize both growing operands and all binary sweeps")
    args = parser.parse_args()
    for n in args.rounds:
        w = spool(n)
        if drive(PULSE*n, w) != (HIGH*n, ()):
            raise AssertionError("incorrect reserve")
        print(f"{n} rounds, {len(w)} residues, cubic bound {120*n**3}")
        if args.literal:
            ticks, u, v = literal(n)
            print(f"  {ticks} binary commands, operands {len(u)} and {len(v)}, empty reserve")
