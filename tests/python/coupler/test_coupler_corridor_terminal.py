import unittest

from research.coupler.corridor_terminal.coupler_corridor_terminal import board, replay


class CorridorTerminalTests(unittest.TestCase):
    def test_single_ray(self):
        for n in range(1, 5):
            for b in (0, 1):
                a = replay(n, str(b))
                v = replay(n, str(b), True)
                self.assertEqual((a.site, a.tick), (286*n+88, 33*n+2))
                self.assertEqual(a.first_change, None if b else 605*n+171)
                self.assertEqual(v.first_change, 605*n+171 if b else None)

    def test_nonconstant_ray(self):
        for bit in ("0", "1"):
            r = replay(1, "011011011"+bit)
            self.assertEqual(r.initial, 0)
            self.assertEqual(r.delivered, int(bit))

    def test_exteriors(self):
        x, y = (board(4, b) for b in ("0", "1"))
        self.assertEqual((x.start, x.left, x.right), (y.start, y.left, y.right))
        self.assertEqual(len(x.data), len(y.data))

    def test_guard(self):
        with self.assertRaises(ValueError):
            replay(1, "01")
        with self.assertRaises(ValueError):
            board(0, "0")


if __name__ == "__main__":
    unittest.main()
