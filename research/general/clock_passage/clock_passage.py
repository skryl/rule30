"""Measure periodic extensions of arithmetic receivers and check three infinite paths."""

import argparse
from pathlib import Path

PAIR = 0x98333983958D9B333
PATHS = Path(__file__).with_name("paths.txt")
HALF = {36: 66, 39: 4}
FULL = {291: 63, 289: 21, 295: 0, 293: 7}
INCREMENT = {136: 1, 272: 2, 544: 4, 1088: 21}


def boundary(t):
    """Two consecutive rays in the carrier, least site first."""
    return (PAIR >> (2 * (t % 34))) & 3


def carrier(period, phase=17):
    """Pack a time series for each ray, earliest tick first."""
    return tuple(sum(((boundary(phase + t) >> i) & 1) << t for t in range(period))
                 for i in range(2))


def candidates(a, b, period):
    """One ray farther west. The only free choice is its initial bit."""
    toggle = a | b
    if toggle.bit_count() % 2:
        return ()
    jump = 1
    while jump < period:
        toggle ^= toggle << jump
        jump *= 2
    mask = (1 << period) - 1
    c = (toggle << 1) & mask
    return c, c ^ mask


def longest(period, width, seed, cutoff=100_000):
    """A longest closing extension of a specified receiver, for finite trees."""
    a, b = carrier(period)
    for i in reversed(range(width)):
        choices = candidates(a, b, period)
        if not choices:
            raise ValueError("the prescribed receiver does not close")
        a, b = choices[(seed >> i) & 1], a
    frontier = [(a, b, seed)]
    depth = visited = 0
    while frontier:
        visited += len(frontier)
        if visited > cutoff:
            raise RuntimeError("tree not exhausted within cutoff")
        following = [(c, a, (word << 1) | (c & 1))
                     for a, b, word in frontier for c in candidates(a, b, period)]
        if not following:
            return depth, frontier[0][2]
        frontier = following
        depth += 1


def examples():
    for width, cases in [(6, HALF), (9, FULL)]:
        for seed, extra in cases.items():
            yield 68, width, seed, extra
    for period, extra in INCREMENT.items():
        for seed in (26, 24, 27, 25):
            yield period, 5, seed, extra


def paths():
    """First doubled ray, entry to a cycle, cycle length, initial strip."""
    for line in PATHS.read_text(encoding="ascii").splitlines():
        first, entry, length, bits = line.split()
        yield int(first), int(entry), int(length), int(bits, 16)


def history(width, seed, period, phase):
    """Run the actual strip in coordinates j = site - tick, east at the high end."""
    mask = (1 << width) - 1
    row = seed
    for t in range(period):
        yield row
        packed = row | (boundary(phase+t) << width)
        row = (packed ^ ((packed >> 1) | (packed >> 2))) & mask
    if row != seed:
        raise AssertionError("strip failed to return")


def seam(row, offset):
    """Two values used directly by the next westward cells."""
    a = (row >> offset) & 1
    return a, a | ((row >> (offset + 1)) & 1)


def check_paths():
    result = []
    for first, entry, length, bits in paths():
        width = entry + length
        rows = list(history(width, bits, 68, 0))
        changed = rows[0] ^ rows[34]
        if width - changed.bit_length() + 1 != first:
            raise AssertionError("first doubled ray")
        shift = 35 if length == 1475 else 1
        # A new copy of this cycle, shifted in time, now has its exact eastern drive.
        for t in range(68):
            if seam(rows[t], 0) != seam(rows[(t + shift) % 68], length):
                raise AssertionError("cycle boundary mismatch")
        result.append((first, entry, length, shift))
    return result


def read_graph(lines):
    """Verify all surviving edges, and trace each first doubling to its cycle."""
    graph = {}
    for line in lines:
        i, active, a, b, left, right = line.split()
        graph[int(i)] = int(active), int(a, 16), int(b, 16), (int(left), int(right))

    def rotations(a, b):
        for _ in range(68):
            yield a, b
            a = (a >> 1) | ((a & 1) << 67)
            b = (b >> 1) | ((b & 1) << 67)

    a0, b0 = carrier(68, 0)
    if graph[0][1:3] == min(rotations(a0, b0)):
        literal = True
    elif graph[0][1:3] == min(rotations(a0, a0 | b0)):
        literal = False
    else:
        raise AssertionError("wrong incoming trace")
    todo = [0]
    depth = {0: 0}
    entries = set()
    for i in todo:
        active, a, b, edges = graph[i]
        if all(z < 0 for z in edges) or (active and all(z >= 0 for z in edges)):
            raise AssertionError("dead end or branch after doubling")
        for bit, j in enumerate(edges):
            if j < 0:
                continue
            c = candidates(a, b, 68)[bit]
            doubled = active or int((c ^ (c >> 34)) & ((1 << 34)-1) != 0)
            expected = min(rotations(c, a if literal else c | a))
            if (doubled, *expected) != graph[j][:3]:
                raise AssertionError("edge does not follow Rule 30")
            if doubled and not active:
                entries.add(j)
            if j not in depth:
                depth[j] = depth[i] + 1
                todo.append(j)
    if len(todo) != len(graph):
        raise AssertionError("unreachable vertex")
    routes = []
    cycles = set()
    for i in entries:
        seen = {}
        j = i
        while j not in seen:
            seen[j] = len(seen)
            j = max(graph[j][3])
        cycle = frozenset(v for v, d in seen.items() if d >= seen[j])
        cycles.add(cycle)
        routes.append((depth[i], seen[j], len(cycle)))
    if sorted(map(len, cycles)) != [1, 1475]:
        raise AssertionError("unexpected cycles")
    return literal, len(graph), sum(t[0] for t in graph.values()), sorted(routes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the receivers and the three paths")
    parser.add_argument("--graph", type=Path, help="verify a graph emitted by continuations.cpp")
    args = parser.parse_args()
    if args.graph:
        with args.graph.open(encoding="ascii") as lines:
            literal, total, doubled, routes = read_graph(lines)
        print("literal" if literal else "effective", total, "survivors,", doubled, "after doubling")
        print("first doubled ray, transient length, cycle length")
        for route in routes:
            print(*route)
        return
    print("period receiver seed extra witness")
    for period, width, seed, expected in examples():
        depth, witness = longest(period, width, seed)
        if depth != expected:
            raise AssertionError((period, width, seed, depth))
        list(history(width + depth, witness, period, 17))
        print(period, width, seed, depth, hex(witness))
    print("first doubled ray, cycle entry, length, phase shift")
    for route in check_paths():
        print(*route)


if __name__ == "__main__":
    main()
