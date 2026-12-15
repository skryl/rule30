"""Check the lifted vectorized search against complete scalar graphs."""

import importlib.util
import itertools
import math
import unittest

from prize_components import components, growth_power


def full_graph(width):
    """Construct every vertex and all four fresh two-tick inputs directly."""
    def step(bits, left, right):
        row = (left,) + bits + (right,)
        return tuple(a ^ (b | c) for a, b, c in zip(row, row[1:], row[2:]))

    graph = []
    for x in range(1 << width):
        bits = tuple((x >> j) & 1 for j in range(width))
        dest = set()
        for first, second in itertools.product((0, 1), repeat=2):
            out = step(step(bits, 0, first), 1, second)
            dest.add(sum(b << j for j, b in enumerate(out)))
        graph.append(dest)
    return graph


def cycles(graph):
    """Two independent DFS passes on the complete graph and its transpose."""
    reverse = [[] for _ in graph]
    for x, neighbors in enumerate(graph):
        for y in neighbors:
            reverse[y].append(x)
    seen = set()
    order = []
    for x in range(len(graph)):
        stack = [x]
        while stack:
            v = stack.pop()
            if v < 0:
                order.append(~v)
            elif v not in seen:
                seen.add(v)
                stack.append(~v)
                stack.extend(graph[v])
    while order:
        root = order.pop()
        if root not in seen:
            continue
        stack = [root]
        group = set()
        while stack:
            x = stack.pop()
            if x in seen:
                seen.remove(x)
                group.add(x)
                stack.extend(reverse[x])
        if len(group) > 1 or root in graph[root]:
            yield frozenset(group)


def train_length(graph, group, d):
    """Find cycles or longest paths in the graph of single d-gap moves."""
    high = {x for x in group if x & 1}
    incoming = dict.fromkeys(high, 0)
    lengths = dict.fromkeys(high, 0)
    gaps = {}
    for x in high:
        states = {x}
        for j in range(1, d + 1):
            states = {y for s in states for y in graph[s]
                      if y in group and bool(y & 1) == (j == d)}
        gaps[x] = states
        for y in states:
            incoming[y] += 1
    roots = [x for x in high if not incoming[x]]
    removed = 0
    while roots:
        x = roots.pop()
        removed += 1
        for y in gaps[x]:
            lengths[y] = max(lengths[y], lengths[x] + 1)
            incoming[y] -= 1
            if not incoming[y]:
                roots.append(y)
    if removed != len(high):
        return None
    return max(lengths.values(), default=0)


def brute_words(graph, group, length):
    """Match each possible train against the uncompressed graph."""
    for word in itertools.product(range(2, 6), repeat=length):
        states = {x for x in group if x & 1}
        for gap in word:
            for j in range(1, gap+1):
                states = {y for s in states for y in graph[s]
                          if y in group and bool(y & 1) == (j == gap)}
        if states:
            yield word


def brute_period(graph, group):
    """Use actual return lengths, then test the label after that many steps."""
    root = next(iter(group))
    states = {root}
    period = 0
    # This includes a path from the root to either end of any edge,
    # followed by that edge if needed and a path back to the root.
    for n in range(1, 2*len(group)+1):
        states = {y for x in states for y in graph[x] if y in group}
        if root in states:
            period = math.gcd(period, n)
    for bit in (0, 1):
        states = {x for x in group if x & 1 == bit}
        for _ in range(period):
            states = {y for x in states for y in graph[x] if y in group}
        if any(x & 1 != bit for x in states):
            return None
    return period


class Growth(unittest.TestCase):
    def test_gaps_on_all_paths(self):
        # No consecutive ones or five consecutive zeros, even outside SCCs.
        graph = full_graph(4)
        self.assertFalse(any(y & 1 for x in range(1, 16, 2) for y in graph[x]))
        zeros = set(range(0, 16, 2))
        for _ in range(4):
            zeros = {y for x in zeros for y in graph[x] if y & 1 == 0}
        self.assertFalse(zeros)

    def test_path_weights(self):
        self.assertEqual(growth_power([(5,)]), 1)
        self.assertIsNone(growth_power([(2,), (3,)]))
        # From 2 either 4 or 5 is possible, but the next gap is forced.
        windows = [(2, 4), (2, 5), (4, 5), (5, 5)]
        self.assertIsNone(growth_power(windows, limit=1))
        self.assertEqual(growth_power(windows), 2)

    def test_invalid_windows(self):
        for windows in ([], [()], [(2,), (2, 3)], [(1,)], [(6,)]):
            with self.assertRaises(ValueError):
                growth_power(windows)


@unittest.skipUnless(importlib.util.find_spec("numpy") and importlib.util.find_spec("scipy"),
                     "requires requirements-components.txt")
class Components(unittest.TestCase):
    def test_exhaustive_graph(self):
        for width in (1, 2, 3, 5, 7, 12, 15):
            graph = full_graph(width)
            expected = {
                group: tuple(train_length(graph, group, d) for d in range(2, 6))
                for group in cycles(graph)
            }
            for mode in ("all", "mixed", "double"):
                with self.subTest(width=width, mode=mode):
                    if mode == "mixed":
                        expected = {g: r for g, r in expected.items() if r.count(0) <= 2}
                    if mode == "double":
                        expected = {g: r for g, r in expected.items() if r[0] not in (0, 1)}
                    actual = components(width, mode)
                    self.assertEqual({frozenset(c.words): c.runs for c in actual}, expected)
                    for c in actual:
                        group = frozenset(c.words)
                        for x, row in zip(c.words, c.edges):
                            self.assertEqual({c.words[j] for j in row if j >= 0}, graph[x] & group)
                        if mode == "all" and width <= 7:
                            self.assertEqual(c.forced_period(), brute_period(graph, group))
                        if mode == "all" and width <= 12:
                            self.assertEqual(list(c.gap_words(3)), list(brute_words(graph, group, 3)))

    def test_invalid_arguments(self):
        with self.assertRaises(ValueError):
            components(0)
        with self.assertRaises(ValueError):
            components(4, "missing")
        with self.assertRaises(ValueError):
            components(7)[0].between_fives()
        with self.assertRaises(ValueError):
            list(components(7)[0].gap_words(0))
