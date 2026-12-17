import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.recurrent.recurrent import _evolve
from research.two.five_joint.two_five_joint import program, replay


class JointTest(unittest.TestCase):
    def test_switch_all_cones(self):
        # Six unconstrained cells on each side of the twenty-cell gate.
        for low in range(64):
            outcomes = [_evolve(low | ((912783 ^ (h << 18)) << 6), 12) & 255
                        for h in (0, 1)]
            for h in (0, 1):
                for high in range(64):
                    x = low | ((912783 ^ (h << 18)) << 6) | (high << 26)
                    y = _evolve(x, 1)
                    self.assertEqual(_evolve(y, 11) & 255, outcomes[h])
                    self.assertEqual(_evolve(y ^ (1 << 22), 11) & 255, outcomes[1-h])

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast to replay the large inverse")
    def test_whole_cone(self):
        for a in (0, 16):
            p = program(a, 3)
            self.assertEqual((p.wire, p.date), (13437, 34987))
            for n in (0, 10**20):
                j = p.mark(n)
                self.assertEqual(p.interval(n, j, j+1), "0")
                self.assertEqual(p.interval(n+1, j, j+1), "1")
                for edit in (0, 1):
                    t = replay(p, n, edit=edit)
                    self.assertEqual(t.wire, n == 0)
                    active = t.wire ^ edit
                    self.assertEqual(t.signed, (1, 1-active))
                    self.assertEqual((t.opened, t.closed), (a, (a-active) % 256))
                    self.assertEqual(t.borrows, tuple(active and a % 4**i == 0 for i in range(1, 5)))
                    self.assertEqual(t.states, (4, 0) if active and a == 0 else (0, 2))
                    self.assertEqual(t.hits, (p.date,) if active and a == 0 else ())


if __name__ == "__main__":
    unittest.main()
