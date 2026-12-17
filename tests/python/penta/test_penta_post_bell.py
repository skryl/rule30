import unittest

from research.penta.post_bell.penta_post_bell import check, payloads


class PostBell(unittest.TestCase):
    def test_input_permutation(self):
        for n in range(1, 7):
            d, logs = payloads(n)
            self.assertEqual(d, n+3)
            for m in range(1, n+1):
                prefixes = {}
                for x, q in logs.items():
                    old = prefixes.setdefault(x[-m:], q[:d+m])
                    self.assertEqual(old, q[:d+m])
                self.assertEqual(len(set(prefixes.values())), 1 << m)

    def test_autonomous(self):
        self.assertEqual(check(5, 2), (30, 226))
        self.assertEqual(check(5, 1), (1, 3))
        with self.assertRaises(ValueError):
            check(2, 2)


if __name__ == "__main__":
    unittest.main()
