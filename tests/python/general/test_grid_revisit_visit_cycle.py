import unittest

from research.general.grid_revisit import grid_revisit_visit as visit
from research.general.grid_revisit import grid_revisit_visit_cycle as cycle
from research.general.grid_revisit import grid_revisit_visit_dispatch as gate
from research.general.orbits.orbits import EXE


class CycleTest(unittest.TestCase):
    def test_periodic_limit(self):
        for a in (0, 1, 255):
            row = cycle.stock(a)
            self.assertEqual(row.left, "0")
            self.assertEqual(row.right, visit.BEAT[::-1])
            self.assertEqual(row.start, -5-24*a)
            for i in (0, 1, 8):
                finite = visit.input(i, a, 3, 1)
                n = visit.port(i)
                self.assertEqual(finite.start+n, row.start)
                self.assertEqual(finite.data[:-16],
                                 "".join(str(row[x]) for x in range(row.start, n-15)))

    def test_first_pair(self):
        engine, r = cycle.replay(255, 1, backend="python")
        self.assertEqual(engine, "python")
        self.assertEqual([u.tick for u in r], [214, 25450])
        self.assertEqual([u.selector for u in r], [1, 0])
        self.assertEqual([u.output for u in r], [0, 1])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for long causal checks")
    def test_feedback(self):
        for a, count in ((255, 5), (7, 2)):
            _, k = cycle.first(a)
            _, normal = cycle.replay(a, count)
            _, trial = cycle.replay(a, count, flip=0)
            for m, (x, y) in enumerate(zip(normal, trial)):
                s = 1-m%2
                self.assertEqual(x.selector, s)
                self.assertEqual(x.marker, gate.data(s))
                self.assertEqual(x.socket, gate.SOCKET)
                self.assertEqual(x.operand, (k+m//2)%4)
                self.assertEqual(x.output, (x.operand+1-s)%4)
                self.assertEqual((y.selector, y.socket, y.marker, y.tick),
                                 (s, x.socket, x.marker, x.tick))
                self.assertEqual(y.operand, x.operand ^ (2 if m >= 2 else 0))
                self.assertEqual(y.output, x.output ^ (2 if m >= 2 else 0))
            for x, y in zip(normal, normal[1:]):
                self.assertEqual(x.output, y.operand)

    def test_literal_mark(self):
        self.assertFalse(cycle.detect(272, 9, backend="python")[1])
        r = cycle.detect(272, 10, backend="python")[1]
        self.assertEqual([(x.tick, x.operand, x.output) for x in r], [(10, 0, 0)])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast to scan two periods")
    def test_every_tick(self):
        actual = cycle.detect(255, 2*98304-1)[1]
        self.assertEqual(actual, cycle.replay(255, 2)[1])
        self.assertEqual([x.tick for x in actual], [214, 25450, 98518, 123754])

    def test_invalid(self):
        for a, pairs, flip in [(-1, 1, None), (0, 0, None), (1, 1, 0), (0, 3, -1)]:
            with self.assertRaises(ValueError):
                cycle.replay(a, pairs, flip=flip)


if __name__ == "__main__":
    unittest.main()
