"""Replay spatial and temporal pair cuts on prescribed moving paths."""

import argparse
from collections import deque
from dataclasses import dataclass

from research.compass_queue.overview import compass_queue as queue
from research.compass.ring import compass_ring as ring
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Layout:
    name: str
    seed: Row
    words: tuple[str, ...]
    west: tuple[str, ...]
    center: tuple[str, ...]
    left_depth: int
    right_depth: int
    right_period: int
    horizon: int

    def age(self, word):
        if self.name == "Ring":
            return ring.P*ring.launch(0, word)+1
        return 64*queue.launch(0, word)+1

    def silent(self):
        for w in set(self.words+self.west+self.center):
            if self.name == "Queue":
                if "1" not in w:
                    raise AssertionError(("can empty", w))
                continue
            seen = set()
            for phase, tape in ring.PILOT.states(w, 12):
                if phase == 2 and tape.startswith("1"):
                    raise AssertionError(("marked tape", w))
                if not tape or (phase, tape) in seen:
                    break
                seen.add((phase, tape))
            else:
                raise AssertionError(("need a longer source check", w))


QUEUE = Layout("Queue", Row("1111"),
               ("1", "01", "10", "11", "001", "010", "011", "100",
                "101", "110", "111", "0001"),
               ("10", "01", "11"), ("1", "01", "10", "11", "001", "100"),
               32, 18, 65536, 15)
RING = Layout("Ring", ring.BASE,
              ("", "0", "1", "00", "01", "010", "110", "1000"),
              ("0", "1"), ("", "0", "1", "00", "01"),
              340, 15, 4096, 45)


def rotate(x, size, delta=1):
    """Bit i of the result is bit (i+delta) mod size of x."""
    delta %= size
    return (x >> delta) | ((x & ((1 << delta)-1)) << (size-delta))


def avoid(pairs, size, target):
    result = (1 << size)-1
    for x, y in pairs:
        result &= ~((x if target[0] == "1" else ~x) &
                    (y if target[1] == "1" else ~y))
    return result


def blocked(allowed, period):
    """Flood fill the graph of depth and phase, in any traversal order."""
    if len(allowed) < 2:
        raise ValueError("need two entry depths")
    seen = allowed[:2]+[0]*(len(allowed)-2)
    pending = deque((0, 1))
    while pending:
        i = pending.popleft()
        if not seen[i]:
            continue
        if i+2 >= len(allowed):
            raise AssertionError(("avoiding path reached end", i))
        after = rotate(seen[i], period, -1)
        for j in range(i, i+3):
            new = after & allowed[j] & ~seen[j]
            if new:
                seen[j] |= new
                pending.append(j)
    return 3+max((i for i, v in enumerate(seen) if v), default=-1)


def columns(samples):
    if samples[-1] != samples[0]:
        raise AssertionError("prefix has not returned")
    return [int("".join(bits)[::-1], 2) for bits in zip(*samples[:-1], strict=True)]


def right(layout, backend):
    """Measure a full period at the right edge of the original seed."""
    n = layout.right_period
    width = layout.right_depth+17
    windows = [(t, t-width, width+1) for t in range(n+1)]
    used, samples = sample(layout.seed, windows, backend)
    data = columns(samples)
    shifted = [[rotate(x, n, layout.age(w)) for x in data] for w in layout.words]
    return used, [[(row[i], rotate(row[i-1], n) if later else row[i+1])
                   for row in shifted] for later in (False, True) for i in range(17, 0, -1)]


def left(layout, backend):
    """Measure actual incoming prefixes and check each 16-tick return."""
    shifted = []
    base = layout.age(layout.west[0])
    width = layout.left_depth+1
    for word in layout.west:
        s = layout.age(word)
        extra = 2*(s-base)
        windows = [(t, -t, width+extra) for t in range(s, s+17)]
        used, samples = sample(layout.seed, windows, backend)
        shifted.append(columns(samples)[extra:])
    return used, [[(row[i], rotate(row[i+1], 16) if later else row[i+1])
                   for row in shifted] for later in (False, True) for i in range(width-1)]


def center(layout, backend):
    """Use ordinary absolute sites and steps of minus one, zero or one."""
    first = -2*layout.age(layout.west[0])
    last = -layout.right_depth-2
    n = layout.horizon
    lo, hi = first-n, last+n
    width = hi-lo+1
    rows = []
    for word in layout.center:
        s = layout.age(word)
        windows = [(t+s, s+lo, width+1) for t in range(n+2)]
        used, samples = sample(layout.seed, windows, backend)
        rows.append([int(x[::-1], 2) for x in samples])
    entry = ((1 << (last-first+1))-1) << n
    return used, entry, width, [[(row[t], row[t+1] if later else row[t] >> 1) for row in rows]
                                for later in (False, True) for t in range(n+1)]


def middle(entry, width, movie, target):
    paths = entry
    for t, pairs in enumerate(movie):
        paths &= avoid(pairs, width, target)
        if not paths:
            return t
        paths |= (paths << 1) | (paths >> 1)
    raise AssertionError(("surviving path", target))


def replay(layout, backend="auto"):
    layout.silent()
    used, west = left(layout, backend)
    also, east = right(layout, backend)
    third, entry, width, strip = center(layout, backend)
    if not used == also == third:
        raise AssertionError("inconsistent backends")
    results = {}
    for temporal in (False, True):
        def half(data):
            n = len(data)//2
            return data[n:] if temporal else data[:n]
        for word in ("00", "01", "10", "11"):
            a = [avoid(x, 16, word) for x in half(west)]
            b = [avoid(x, layout.right_period, word) for x in half(east)]
            results["time" if temporal else "space", word] = (
                blocked(a, 16), middle(entry, width, half(strip), word),
                blocked(b, layout.right_period))
    return used, results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for item in (QUEUE, RING):
        name, report = replay(item, args.backend)
        print(item.name, name, "left depths / middle tick / right depths")
        for (direction, pair), values in report.items():
            print(direction, pair, *values)
