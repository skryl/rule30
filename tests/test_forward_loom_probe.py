import unittest

from research.forward_loom.probe.forward_loom_probe import Report, packed, replay, split, step


class ProbeTests(unittest.TestCase):
    def test_address(self):
        for n in [*range(40), 127, 128, 255, 256]:
            want = Report(n//2, n % 2, n, n+1, 4*(n+1))
            self.assertEqual(replay(0, 1 << n), want)
            self.assertEqual(replay(0, 1 << n, suffixes=(2**80-1, 12345)), want)

    def test_hide(self):
        self.assertIsNone(replay(2, 6))
        with self.assertRaises(ValueError):
            split(0, 1 << 6, limit=3)
        with self.assertRaises(ValueError):
            replay(-1, 0)

    def test_small(self):
        for x in range(32):
            for y in range(32):
                r = replay(x, y)
                self.assertEqual(replay(x, y, suffixes=(123, 456)), r)
                for rail in [[0]*17, [1]*17, [1, 0]*9, [0, 1, 1, 1]*5]:
                    a, b = packed(rail, x, 16), packed(rail, y, 16)
                    for _ in range(min(17, r.first_difference if r else 17)):
                        self.assertFalse((a ^ b) & (1 << 16))
                        a, b = step(a), step(b)


if __name__ == "__main__":
    unittest.main()
