import unittest
from itertools import product

from research.general.orbits.orbits import sample
from research.penta.veil.penta_veil import MATCH, Q, compile_row, dimensions, fit, replay, rep
from research.general.rule30.rule30 import Program, words


class Veil(unittest.TestCase):
    def test_independent_setup(self):
        for boot in (False, True):
            for n in (1, 2, 3):
                batch = [w for w in words(n) if len(w) == n]
                phases = {fit(w, boot) for w in batch}
                self.assertEqual(len(phases), len(batch))
                self.assertLessEqual(max(phases), (2 + boot)*rep(n))
                for w in batch:
                    row = compile_row(w, boot)
                    self.assertEqual(row.start, -2*(Q.P*3*rep(n)+1))
                    self.assertEqual(row.start + len(row.data), len(Q.header))
                    self.assertEqual((row.left, row.right), ("0", "0"))
                    checks = replay(w, Program(("",)), n, boot)
                    self.assertEqual(len(checks), (1 + boot)*n)
                    self.assertEqual(dimensions(checks[-1].next_time), (n, n, n))
        with self.assertRaises(ValueError):
            fit("")

    def test_generated(self):
        for s in product(("", "0", "1"), repeat=2):
            p = Program(s)
            for w in ("0", "1", "01", "10", "11"):
                replay(w, p, 3)
        c = replay("0001", Program(("10000", "10", "10000", "0", "00010")), 5)
        self.assertEqual(c[-2].written, "0")
        self.assertEqual(c[-2].keys[0].ray, c[-1].head.ray)
        self.assertEqual(c[-1].head.bit, 0)

    def test_matched(self):
        for boot, pair, t in ((False, (18, 16), 97120), (True, (10, 24), 129888)):
            for bit, w in enumerate(("10", "01")):
                self.assertEqual(fit(w, boot), pair[bit])
                moves = replay(w, MATCH, 4, boot)
                z = moves[-1].head
                self.assertEqual((z.tick, z.site, z.bit), (t, t-39, bit))
                self.assertEqual([m.head.bit for m in moves[:-4]], [0, 1] if boot else [])
                self.assertEqual(list(MATCH.states(w, 4))[-1][1], w if bit else "")
                visits = [c for m in moves for c in (m.head, *m.keys) if c.tick <= t]
                _, bits = sample(compile_row(w, boot), [(x.tick, x.site, 1) for x in visits])
                self.assertEqual(list(bits), [str(x.bit) for x in visits])


if __name__ == "__main__":
    unittest.main()
