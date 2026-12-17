import unittest
from itertools import product

from research.quick_library.chain import quick_library_chain as chain
from research.general.rule30.rule30 import words


class Chain(unittest.TestCase):
    def test_levels(self):
        self.assertEqual([chain.ray(e) for e in range(8)],
                         [17, 16, 14, 10, 3, -2, -7, -9])
        self.assertEqual(chain.rule(chain.ROOT), chain.Rule(0, 0, 1))
        self.assertEqual(chain.rule(chain.Stage(1, 193)), chain.Rule(0, 0, 0))
        self.assertEqual(chain.rule(chain.Stage(2, 194)), chain.Rule(2, 1, 0))
        self.assertEqual(chain.rule(chain.Stage(2, 578)), chain.Rule(1, 1, 1))

    def test_all_four_per_link_and_band_comparison(self):
        for i in range(5):
            c = chain.Stage(i, 11)
            visits = set()
            for m in range(4):
                _, rows = chain.replay(c, m, 1, diagnostic=True)
                visits.add(rows[0][3:5])
            self.assertEqual(len(visits), 4)

    def test_request_and_complete_register(self):
        for a, data in product((0, 1), words(3)):
            for tail in ("0", "1"):
                m = chain.request(chain.ROOT, a, data, tail)
                self.assertEqual(chain.ROOT.read(m), a)
                _, rows = chain.replay(chain.ROOT, m, len(data), tail=tail)
                self.assertEqual("".join(str(y[4]) for y in rows), data)
                self.assertTrue(all(y[7] == z[3] for y, z in zip(rows, rows[1:])))

    def test_compiled_input(self):
        _, m, rows = chain.programmed(1, "10110", "0")
        self.assertEqual(m, 89)
        self.assertEqual([row[6] for row in rows], [1, 2, 5, 8, 9])
        self.assertEqual((chain.prepared(m).left, chain.prepared(m).right),
                         (chain.BASE.left, chain.BASE.right))
        self.assertEqual(chain.programmed(0, "", "")[1], 0)

    def test_observer_without_visit_number(self):
        seed = chain.prepared(3)
        rows = chain.decode(seed, 6)
        _, expected = chain.replay(chain.ROOT, 3, 6, compiled=True)
        self.assertEqual(rows, expected)
        self.assertEqual(rows[:3], [(0, 17, 16, 1, 0, 1, 1, 1),
                                    (1, 16, 14, 1, 1, 1, 2, 0),
                                    (2, 14, 10, 0, 0, 1, 4, 1)])

    def test_switch_all_timing_branches(self):
        self.assertEqual(chain.switch()[1], set(product((0, 1), repeat=3)))
        self.assertEqual(chain.switch(2, backend="python")[0], "python")

    def test_boolean_result_becomes_next_address(self):
        for f, q, r, z in product((0, 8, 9, 15), (0, 1), (0, 1), (0, 1)):
            _, t, a, rows = chain.carry(f, q, r, z, "1")
            self.assertEqual(rows[0][0], t+2+chain.DELAYS[f])
            self.assertEqual(rows[0][3], a)
            self.assertEqual(a, z ^ (f >> (q+2*r) & 1))
        self.assertEqual(chain.carry(8, 1, 1, 0, "10", "1")[2], 1)

    def test_high_earliest_visit(self):
        m = chain.request(chain.ROOT, 0, "11", "10", after=13)
        self.assertGreaterEqual(m, 13)
        self.assertEqual(chain.ROOT.read(m), 0)

    def test_invalid(self):
        for action in (lambda: chain.switch(0), lambda: chain.prepared(-3),
                       lambda: chain.replay(chain.Stage(1, 1), 0, 1, compiled=True),
                       lambda: chain.carry(-1, 0, 0, 0, ""),
                       lambda: chain.request(chain.ROOT, 0, "2"),
                       lambda: chain.request(chain.ROOT, 7, "")):
            with self.assertRaises(ValueError):
                action()


if __name__ == "__main__":
    unittest.main()
