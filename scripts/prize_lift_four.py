"""Generate the two periodic-preimage certificates for PrizeLiftFour.lean.

Only 40 of the 3^5 scanner states are on cycles with distinct readings
two periods apart. Pairing them suffices to check the fourth inverse tick.
All graph computations here are a source of hints for the Lean kernel.
"""
from itertools import product
from math import gcd
from pathlib import Path
import sys

from center_lift_ranks import components


def update(q, bit):
    return 2 if bit ^ (q != 0) else int(q == 2)


def go(state, bit):
    a, b, c, u, w = state
    a = update(a, bit)
    b = update(b, a == 2)
    c = update(c, b == 2)
    return a, b, c, update(u, c == 2), update(w, c == 2)


def swap(state):
    a, b, c, u, w = state
    return a, b, c, w, u


def rot(pair):
    u, v = pair
    return v, swap(u)


def index(state):
    return sum(d * 3**i for i, d in enumerate(state))


def pack(width, values):
    assert all(0 <= n < 1 << width for n in values)
    return sum(n << (width * j) for j, n in enumerate(values))


def singles():
    nodes = sorted(product(range(3), repeat=5), key=index)
    graph = {s: [go(s, b) for b in (0, 1)] for s in nodes}
    height = {}
    live = []
    for group in components(graph):
        s = next(iter(group))
        if s[3] == s[4]:
            assert all(v[3] == v[4] for v in group)
            rank = 0
        else:
            rank = 1 + max((height[w] for v in group for w in graph[v] if w not in group),
                           default=0)
            if len(group) > 1 or s in graph[s]:
                live.extend(group)
        height.update(dict.fromkeys(group, rank))
    live.sort(key=index)
    assert len(live) == 40
    lookup = {s: i for i, s in enumerate(live)}
    for s, dest in graph.items():
        for w in dest:
            assert height[w] <= height[s]
            if height[w] == height[s] > 0:
                assert s in lookup
    values = [64 * height[s] + lookup.get(s, 40) for s in nodes]
    return live, pack(16, values), pack(8, [index(s) for s in live])


def tick(phase):
    if phase == 0:
        return 0
    return 1 + phase % 8 if phase <= 8 else 19 - phase


def pairs(live):
    nodes = [(u, v) for v in live for u in live]
    lookup = set(live)
    graph = {}
    for s in nodes:
        dest = [tuple(go(y, bit) for y in s) for bit in (0, 1)]
        graph[s] = [z for z in dest if all(t in lookup for t in z)]
    values = {}
    for rank, group in enumerate(components(graph), 1):
        root = next(iter(group))
        if rot(root) not in group:
            assert all(rot(s) not in group for s in group)
            values.update(dict.fromkeys(group, 16 * rank))
            continue
        # The shift by one period stays inside this component, but the
        # cyclic class moves. Only the phases modulo 8 or 2 are needed.
        todo = [root]
        distance = {root: 0}
        period = 0
        while todo:
            s = todo.pop()
            for t in graph[s]:
                if t not in group:
                    continue
                if t in distance:
                    period = gcd(period, distance[s] + 1 - distance[t])
                else:
                    distance[t] = distance[s] + 1
                    todo.append(t)
        assert period in (2, 16)
        for s in group:
            phase = 9 + distance[s] % 2 if period == 2 else 1 + distance[s] % 8
            values[s] = 16 * rank + phase
    for s, dest in graph.items():
        assert values[s] != values[rot(s)]
        rank, phase = divmod(values[s], 16)
        for t in dest:
            r, h = divmod(values[t], 16)
            assert r < rank or (r == rank and h == tick(phase))
    return pack(16, [values[s] for s in nodes])


def lines():
    live, heights, inverse = singles()
    for name, value in [('heights', heights), ('inverse', inverse), ('marks', pairs(live))]:
        yield f'private def {name} : Nat := {hex(value)}'


if __name__ == '__main__':
    if sys.argv[1:] == ['--check']:
        src = (Path(__file__).resolve().parents[1] / 'Rule30' / 'PrizeLiftFour.lean').read_text()
        for line in lines():
            if line not in src:
                sys.exit(f'Out of date: {line.split()[2]}')
        print("Matched all three packed constants.")
    else:
        print(*lines(), sep='\n')
