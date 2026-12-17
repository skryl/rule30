"""Listen at two stationary sites while a moving register passes and recedes."""
import argparse

from research.general.recurrent.recurrent import _evolve
from research.general.recurrent_range import recurrent_range as rr

WORDS = ("00", "10", "01", "11")
PORTS = ("00", "1*", "01", "1*")


def sample(row, site, first, last):
    """Raw adjacent pairs from one exact cone, inclusive, western bit low."""
    if first < 0 or first > last:
        raise ValueError("need a nonempty time interval")
    lo, hi = site-last, site+1+last
    x = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    x = _evolve(x, first)
    for tick in range(first, last+1):
        yield (x >> (last-tick)) & 3
        x ^= (x >> 1) | (x >> 2)


def window(address, site, visit):
    """An upper bound on the delay for the two runs to differ again."""
    earliest = 146 if address == rr.MODE else 1
    if address not in (rr.MODE, rr.DATA) or visit < earliest:
        raise ValueError("visit is outside the certified range")
    moving = address-96*visit
    if moving > site:
        raise ValueError("the compared register has not yet passed the station")
    first = 208*visit
    return first, first+site-moving


def compare(site, address, visit):
    """The three initial rows here differ only at the selected raw input."""
    first, last = window(address, site, visit)
    left = rr.start(0, 1)
    right = rr.start(1, 1) if address == rr.MODE else rr.start(0, 0)
    ordinary = sample(left, site, first, last)
    changed = sample(right, site, first, last)
    for t, (a, b) in enumerate(zip(ordinary, changed), first):
        if PORTS[a] != PORTS[b]:
            return t, WORDS[a], WORDS[b]
    raise AssertionError("the fixed gate histories should differ")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", action="store_true", help="change the mode instead of the data")
    parser.add_argument("--site", type=int, default=0)
    parser.add_argument("--visit", type=int, help="default is the first certified visit")
    args = parser.parse_args()
    address = rr.MODE if args.mode else rr.DATA
    v = args.visit
    if v is None:
        v = max(146 if args.mode else 1, (address-args.site+95)//96)
    try:
        lo, hi = window(address, args.site, v)
    except ValueError as exc:
        parser.error(str(exc))
    t, u, w = compare(args.site, address, v)
    print(f"Fixed sites {args.site} and {args.site+1}, ticks {lo} through {hi}")
    print(f"First different gate inputs in this interval at tick {t}, raw pairs {u} and {w}")
