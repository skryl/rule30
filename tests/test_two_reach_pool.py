from itertools import product
from unittest import TestCase

from research.double.live_grid.double_live_grid import Instruction as I, State
from research.double.live_paths import double_live_paths as paths
from research.two_reach.pool import two_reach_pool as pool


class PoolTest(TestCase):
    def test_prefixes_exact_by_small_exhaustion(self):
        # Independent oracle only. The generator never iterates over full tables.
        labels, pc, h = 2, 0, 3
        expected = set()
        for p in product(pool.catalog(labels), repeat=labels):
            for x in range(h+1):
                for y in range(h+1-x):
                    s, edges = State(pc, x, y), []
                    for _ in range(h):
                        op = p[s.pc].kind
                        if op == "decX" and not s.x:
                            op = "zeroX"
                        if op == "decY" and not s.y:
                            op = "zeroY"
                        if op == "halt":
                            op = "wait"
                        s = s.step(p)
                        edges.append((op, s.pc))
                    expected.add(tuple(edges))
        actual = pool.pool(labels, pc, h)
        self.assertEqual(len(actual), 145)
        self.assertEqual(len(actual), len(expected))
        self.assertEqual(set(actual), expected)
        self.assertLessEqual(len(actual), pool.cap(labels, h))

    def test_equivalent_tests_and_guard_pruning(self):
        p = (I("decX", 0, 1), I("decY", 1, 1))
        h = 8
        live = pool.prefixes(2, 0, h)
        for candidate in live:
            u = pool.clause(candidate, 0, False)
            v = pool.clause(candidate, 0)
            self.assertEqual((len(u), len(v)), (17, 9))
            self.assertEqual(u[-1], v[-1])
            for x, y in product((0, 1, 3, 10**50), repeat=2):
                def passes(tests):
                    return all(paths.read(p, x, y, a) for a in tests[:-1])
                self.assertEqual(passes(u), passes(v))

    def test_unbounded_registers_and_critical_boundary(self):
        p = (I("decX", 0, 1), I("halt"))
        h = 7
        for shorten in (True, False):
            groups = pool.clauses(len(p), 0, h, shorten)
            duration = pool.duration(groups)
            self.assertLessEqual(duration, pool.upper(len(p), h, shorten))
            for x in (0, 1, 6, 7, 100**20):
                w = tuple(pool.program(groups, p, x, 1))
                self.assertEqual(paths.cost(w), duration)
                match = [i for i, tests in enumerate(groups)
                         if all(paths.read(p, x, 1, a) for a in tests[:-1])]
                self.assertEqual(len(match), 1)
                self.assertEqual(paths.evaluate(w), 0 if x < h else 2)
                offset = (4*len(groups[0])+3)*match[0]+4*len(groups[0])
                self.assertEqual(paths.evaluate(w, flip=offset), 2 if x < h else 0)

    def test_compact_physical_flip(self):
        p = (I("halt"),)
        groups = pool.clauses(1, 0, 0)
        row = pool.install(groups, p, 4, 9)
        point = pool.boundary(row, groups, 0, len(groups[0]))
        self.assertEqual(paths.probe(row, point), (0, True))
        self.assertEqual(paths.probe(row, point, flip=True), (0, False))

    def test_quadratic_witness(self):
        p = (I("decX", 0, 1), I("decY", 1, 2), I("halt"))
        h = 5
        groups = pool.clauses(3, 0, h)
        witnesses = set()
        for x in range(h-1):
            for y in range(h-1-x):
                passing = [i for i, tests in enumerate(groups)
                           if all(paths.read(p, x, y, a) for a in tests)]
                self.assertEqual(len(passing), 1)
                witnesses.update(passing)
        self.assertEqual(len(witnesses), h*(h-1)//2)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            pool.pool(0, 0, 0)
        with self.assertRaises(ValueError):
            pool.clauses(2, 1, -1)
