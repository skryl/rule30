"""Replay signed two-counter layouts, checking each physical tick and full return.

Run from the repository root with python tests/double_counter_sweep.py.
"""
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from research.double.counter.double_counter import State, TICKS, decode, install, replay, whole_step


def check(s, guarded, wide):
    dates = s.events()
    first = min(min(dates), 0)-4
    last = max(max(dates), 0)+4
    layout = dict(guarded=guarded, wide=wide)
    raw = replay(s.at(first), last-first, **layout)
    if raw.reports != {(i-first)*TICKS: j for i, j in dates.items()} or raw.launches[-first][2] != s:
        raise AssertionError(("dates", s, layout))
    row = install(s, **layout)
    if decode(row, guarded_mask=s.mask if guarded else None) != s or not whole_step(s, **layout):
        raise AssertionError(("return", s, layout))
    return len(raw.launches), raw.ticks, len(dates), sum(t == 3 for t in dates.values())


if __name__ == "__main__":
    states = [State(a, b, c) for a, b, c in product(range(16), range(-2, 3), range(-2, 3))]
    masks = [0, 1, 0xaaaa, 0x5555, 0xfffe, 0xffff, 0x007f, 0x8001]
    pairs = [(0, 0), (2, -3), (-4, 2)]
    states.extend(State(a, b, c, m) for a, m, (b, c) in product(range(16), masks, pairs))
    print("layout     seeds launches    ticks reports joint")
    for name, g, w in (("guarded", True, False), ("stored", False, False), ("wide", False, True)):
        runs = [check(s, g, w) for s in states]
        print(f"{name:<10}{len(runs):6d}"+"".join(f"{sum(v):8d}" for v in zip(*runs)), flush=True)
