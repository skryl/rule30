"""Check the growing protected region of the eight-tick Beat receiver."""

from research.coupler.beat.coupler_beat import bit
from research.general.orbits.orbits import sample


def excluded():
    """All 16-bit prefixes force either a failed check or the alignment.

    Work backward from the last of nine high samples. Keep words consistent
    with all samples and a failure to align at tick 15. Each next neighbor
    can be chosen independently.
    """
    size = 1 << 16
    hi = size >> 1
    steps = [[((2*x+c) ^ (x | (x >> 1))) % size for x in range(size)]
             for c in (0, 1)]
    viable = [i % 4 == 2 for i in range(size)]
    for t in reversed(range(64)):
        table = steps[bit(1+10*t)]
        viable = [viable[y] or (x < hi and viable[y ^ hi])
                  for x, y in enumerate(table)]
        if t % 8 == 0:
            viable = [ok and x % 4 == 2 for x, ok in enumerate(viable)]
        if t == 15:
            target = sum(bit(j-8) << j for j in range(12))
            viable = [ok and x % 4096 != target for x, ok in enumerate(viable)]
    return not any(viable)


def check(row, blocks, backend="auto"):
    """For anchor 1 scan the whole rightward part of the growing region."""
    if blocks < 0:
        raise ValueError("negative number of blocks")
    end = 64*blocks+8
    name, lines = sample(row, [(t, 0, 3+10*min(t//15, blocks)) for t in range(end+1)], backend)
    first = "".join(w[0] for w in lines).find("00")+1 or None
    earliest = None
    for t, word in enumerate(lines[:15*blocks+1]):
        for i, seen in enumerate(word):
            if int(seen) == bit(i-1+10*t):
                continue
            k = max(0, (i-2+9)//10)
            if first is None or first > t+49*k+8:
                raise AssertionError((i, t, k, first))
            if earliest is None:
                earliest = (t, i, k)
            break
    return name, earliest, first
