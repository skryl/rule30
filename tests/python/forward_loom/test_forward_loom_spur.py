import unittest

from research.forward_loom.spur.forward_loom_spur import example, tick


class SpurTest(unittest.TestCase):
    def test_pass(self):
        for extra in (0, 2, 3):
            _, reg, first = example(1, extra)
            self.assertEqual((reg, first), (4, 301) if extra == 0 else (0, None))
        for h in range(4):
            for b in ("0", "1"):
                _, reg, first = example(h, 0, leading=b)
                self.assertEqual((reg, first), (4, 100 * (2 ** (h + 1) - 1) + int(b)))

    def test_latch_and_duplicate(self):
        for r in range(9):
            for p in range(8):
                for t in range(4):
                    self.assertEqual(tick(r, p, False, t), r)
                    q = tick(r, p, True, t)
                    self.assertEqual(tick(q, p, True, t), q)
                    if r == 4:
                        self.assertEqual(q, 4)


if __name__ == "__main__":
    unittest.main()
