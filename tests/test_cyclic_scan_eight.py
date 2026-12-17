import itertools
import random
import unittest

from research.cyclic.scan_eight import cyclic_scan_eight as e


class CoupledEightTests(unittest.TestCase):
    def test_alternating_arbitrary_tables(self):
        rng = random.Random(1708)

        def entry():
            return rng.randrange(2), tuple(rng.randrange(4) for _ in range(rng.randrange(4)))

        for _ in range(70):
            machine = tuple(tuple(entry() for _ in range(4)) for _ in range(2))
            w = tuple(rng.randrange(4) for _ in range(rng.randrange(6)))
            q, b = rng.randrange(2), rng.randrange(2)
            frames = list(e.history(machine, q, w, 4, b))
            self.assertEqual(len(frames[0][0].word), 8*len(w)+4*q)

    def test_drain_after_switch(self):
        table = ((1, ()),)*4
        a, b, c = list(e.history((table, table), 0, (3,), 2))
        self.assertEqual(a[0], e.Row(0, 0, '00000100'))
        self.assertEqual(b[0], e.Row(8, 0, '0000'))
        self.assertEqual(c[0], e.Row(12, 4, ''))

    def test_every_pair_and_following_carry(self):
        for a, b, c, d in itertools.product((0, 1), repeat=4):
            w = (2*a+b, 2*c+d, 3, 0)
            _, (_, q, out), _ = rows = list(e.history(e.MACHINE, 0, w, 2))
            first = 7
            last = e.target(0, out[:3+(a & b)])
            self.assertEqual(int(rows[1][0].word[first]), a & b)
            self.assertEqual(int(rows[2][0].word[last]), ((a & b) ^ c) & d)
            self.assertEqual(q, w.count(3) % 2)

    def test_growth_and_injectivity(self):
        for n in range(4):
            results = set()
            for w in itertools.product(range(4), repeat=n):
                for q in range(2):
                    rows = list(e.history(e.MACHINE, q, w, 3))
                    for (now, _, v), (after, _, u) in zip(rows, rows[1:]):
                        self.assertEqual(len(u), 3*len(v)+v.count(3))
                        self.assertTrue(len(v) <= u.count(3) <= 2*len(v))
                        self.assertEqual(len(after.word), e.charge(v))
                        self.assertEqual(after.clock, now.clock+len(now.word))
                    self.assertNotIn(rows[-1][1:], results)
                    results.add(rows[-1][1:])

    def test_generated_single_erasure(self):
        for start in range(4):
            for q in range(2):
                rows = list(e.history(e.MACHINE, q, (start,), 6))
                for n, (row, _, _) in enumerate(rows[3:], 3):
                    j, old, new = e.intervene(row, n % 2)
                    self.assertEqual(row.word[j], '1')
                    self.assertNotEqual(old, new)


if __name__ == '__main__':
    unittest.main()
