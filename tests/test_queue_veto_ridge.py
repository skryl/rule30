import unittest
from itertools import product

from research.queue_veto.ridge.queue_veto_ridge import BIAS, PAIRS, coded, pin_index, program, source


class GrowingRace(unittest.TestCase):
    def test_layout(self):
        for n in range(6):
            for bits in product("01", repeat=n):
                data = "".join(bits)
                code = coded(data)
                duplicate = "".join(c+c for c in code)
                payload = program(1, 0, data)[3]
                self.assertEqual(len(payload), 898+4*n)
                self.assertEqual(payload.count("1")-payload.count("0"), 896)
                self.assertEqual(payload[896::2], code)
                for i, c in enumerate(data):
                    for d in (0, 1):
                        k = pin_index(i, d)
                        self.assertEqual(duplicate[k-900], c)
                        self.assertEqual(payload[k-4-d], c)

    def test_signed_bound(self):
        for a, b in PAIRS:
            for k, rule in enumerate(program(a, b, "11001")):
                delta = BIAS[(k+1) % 7]-BIAS[k]
                self.assertGreaterEqual(delta+7, 1)
                self.assertGreaterEqual(delta+7*(rule.count("1")-rule.count("0")-1), 1)

    def test_source(self):
        for data in ("", "0", "11", "0110110"):
            for (a, b), (i, j) in product(PAIRS, PAIRS):
                stopped, amount = source(a, b, data, i, j)
                self.assertEqual(stopped, not ((a ^ i) or (b ^ j)))
                if stopped:
                    self.assertEqual(amount, 3)
                else:
                    self.assertGreater(amount, 900)


if __name__ == "__main__":
    unittest.main()
