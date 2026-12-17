"""Finite replay of Warp's compact Switch on both values of a generated zero flag."""

from functools import lru_cache

from research.copper.twill.copper_twill import ID, SWAP, commands, launch, sector
from research.forward_loom.switch.forward_loom_switch import PROFILE, build
from research.general.orbits.orbits import sample


@lru_cache(maxsize=8)
def carrier(x, hit, miss):
    """k=0, decX. The growth emits a first-site flag iff X marks cell 0."""
    if any(a not in (0, 1) for a in (x, hit, miss)):
        raise ValueError("binary input expected")
    script = [SWAP]
    for i in (0, 1):
        high = i == 0 and x == i
        script.extend([ID, *commands("11" if high else "00"), (2, 2, 2) if high else ID])
    script.extend([(1, 1, 0), (1-hit, 1-miss, 1-miss)])
    ops = build(script)+"s"*22
    return launch(sector(ops), PROFILE[0][0]), 8+2717*len(ops)


def replay(x, hit=1, miss=0, *, edit=False, backend="auto"):
    """Read before lookup, after lookup and after the idle swaps."""
    row, a = carrier(x, hit, miss)
    taps = [(78*j, a-39*j+4, 1) for j in (40, 44, 66)]
    return sample(row, taps, backend, flip=taps[1][:2] if edit else None)
