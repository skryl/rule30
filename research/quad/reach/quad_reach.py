"""Test a route into the stationary Rule 30 alarm.

The ordinary orbit has no edits. A separate diagnostic copy flips one
cell at the chosen start time. A list of optional commands can suppress
side effects only by restoring ordinary values at sites above 1.
"""

from __future__ import annotations

import argparse
from collections import Counter

from research.quad.remote.quad_remote import input_word
from research.quad.station.quad_station import MARK, PERIOD, carrier, controller, evolve


def sensitivity(row: int) -> list[tuple[int, int]]:
    """Bit p tests a flip at p. Return masks to p and p-1 after 1,2,3 ticks."""
    limit = (1 << (row.bit_length() + 5)) - 1
    delta = {0: limit}
    pairs = []
    for d in range(1, 4):
        new = {}
        for k in range(-d, d + 1):
            # Align cell p+k and its right neighbor to column p.
            c = row >> k if k >= 0 else row << -k
            r = c >> 1
            new[k] = (delta.get(k - 1, 0) ^ (c | r) ^
                      ((c ^ delta.get(k, 0)) | (r ^ delta.get(k + 1, 0))))
        delta = new
        pairs.append((delta[0], delta[-1]))
        row = row << 1 ^ (row | row >> 1)
    return pairs


def plan(rows: list[int], width: int, start: int, site: int, target: int):
    """Find a path of active local comparisons backwards from the receiver."""
    low = ~31
    active = {start: 1 << site}
    effects = {}
    for t in range(start, target - 4):
        row = rows[t] >> (width - t - 1)
        effects[t] = sensitivity(row)
        for d, (stationary, left) in enumerate(effects[t], 1):
            reach = active[t] & stationary | (active[t] & left) >> 1
            if d == 1:
                reach |= active[t] << 1
            active[t + d] = active.get(t + d, 0) | (reach & low)
    # Each tuple names the launch at site 5 and subsequent kept sites.
    for source, end in [(31, ()), (30, (4,)), (27, (4, 3, 4)),
                        (27, (4, 3, 2)), (28, (4,))]:
        when = target - 35 + source
        if not active.get(when, 0) & (1 << 5):
            continue
        candidate = [(when, 5)] + [(when + i, j) for i, j in enumerate(end, 1)]
        if not all(p + 1 == q or rows[t] >> (width - t + q - 1) & 1 == 0
                   for (t, p), (_, q) in zip(candidate, candidate[1:])):
            continue
        t, p = candidate[-1]
        edited = rows[t] ^ (1 << (width - t + p - 1))
        if not (evolve(edited, target - t) ^ rows[target]) >> (width - target) & 1:
            continue
        links = []
        t, p = when, 5
        while t > start:
            links.append((t, p))
            # Try short comparisons first.
            choices = []
            for d in range(1, min(t - start, 3) + 1):
                hold, left = effects[t - d][d - 1]
                for q, mask in [(p + 1, left), (p, hold)]:
                    if active[t - d] & mask & (1 << q):
                        choices.append((t - d, q))
            if not choices:
                assert active[t - 1] & (1 << (p - 1))
                choices.append((t - 1, p - 1))
            t, p = choices[0]
        assert p == site
        return dict(reversed(links)) | dict(candidate[1:])
    raise ValueError("The requested sample is too early for the path search")


def replay(word: int, sample: int, boundary: int, visit: int, show: bool) -> int:
    if not 0 <= sample < boundary < visit:
        raise ValueError("Use sample < boundary < visit")
    start = PERIOD * boundary
    initial = PERIOD * sample + 35
    target = PERIOD * visit + 35
    site = 1 + start - initial
    field, width = controller(visit + 1)
    rows = [field | word << width]
    for _ in range(target + 237):
        rows.append(evolve(rows[-1], 1))
    # The earlier answer reaches the prescribed record directly.
    v = evolve(rows[initial] ^ (1 << (width - initial)), start - initial)
    assert (v ^ rows[start]).bit_length() == width - start + site
    commands = plan(rows, width, start, site, target)
    y = rows[start] ^ (1 << (width - start + site - 1))
    alone = evolve(y, target - start)
    counts = Counter()
    for t in range(start + 1, target + 1):
        y = evolve(y, 1)
        if t in commands:
            keep = commands[t]
            mask = sum(1 << (width - t + j - 1)
                       for j in range(max(2, keep - 4), keep + 5) if j != keep)
            edits = mask & (y ^ rows[t])
            assert edits.bit_count() <= 8
            counts[edits.bit_count()] += 1
            y ^= edits
            assert y ^ rows[t] == 1 << (width - t + keep - 1)
    offset = width - target
    assert not ((y ^ rows[target]) & ((1 << offset) - 1))
    assert y >> (offset - 26) & ((1 << 26) - 1) == MARK
    ordinary = rows[target] >> offset & 1
    direct = alone >> offset & 1
    tested = y >> offset & 1
    assert ordinary ^ tested == 1
    reset = evolve(y, 237)
    assert carrier(reset >> (offset - 237), ordinary)
    assert not ((reset ^ rows[target + 237]) & ((1 << (offset - 237)) - 1))
    if show:
        print(f"tick {start}   flip record at site {site}")
        print(f"tick {target}   sample at site 1")
        print(f"ordinary = {ordinary}   one flip alone = {direct}   with suppressions = {tested}")
        print(f"{sum(k * v for k, v in counts.items())} cells restored over "
              f"{len(commands) - counts[0]} ticks, at most {max(counts)} per tick")
        print(f"tick {target + 237}   controller restored")
    return direct ^ ordinary


def check() -> None:
    outcomes = set()
    for p in (0, 1):
        for q in (0, 1):
            for sample, boundary, visit in [(0, 2, 12), (1, 2, 12), (0, 4, 16)]:
                outcomes.add(replay(input_word(p, q), sample, boundary, visit, False))
    assert outcomes == {0, 1}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sample", type=int, default=0)
    parser.add_argument("--boundary", type=int, default=4)
    parser.add_argument("--visit", type=int, default=16)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
        print("12 separate comparisons passed")
    replay(input_word(0, 0), args.sample, args.boundary, args.visit, True)
