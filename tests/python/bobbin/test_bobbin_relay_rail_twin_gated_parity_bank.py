"""Physical and symbolic tests for the modified count receiver."""

import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_bank as bank


class BankTests(unittest.TestCase):
    def test_setup(self):
        for n in range(90):
            size = bank.extent(n)
            self.assertLessEqual(1 << n, size)
            self.assertLess(size, 2 << n)
            self.assertEqual((bank.pair.bias(size)+62) % (1 << n), 0)

    def test_plate(self):
        x = bank.demo(29, 0)
        self.assertEqual((x.start, x.left, x.right), (-1123, "10", "0"))
        self.assertEqual(int(x.data[:216], 2), bank.PLATE)
        self.assertTrue(all(x[i] == int(i % 2 == 0) for i in range(-1340, -1123)))
        mask = (1 << 272)-1
        f = int("".join(str(x[-908-j]) for j in reversed(range(272))), 2)
        self.assertEqual(bank.drive(f, bank.PULSE[2:]+bank.PULSE, mask), bank.seed(272))

    def test_taps(self):
        self.assertEqual(bank.taps(15),
                         (33, 123, 124, 126, 127, 132, 133, 135, 137, 139, 142, 143, 145, 147, 150))

    def test_calibration(self):
        taps = bank.taps(9)
        mask, states = bank.clock(9)
        for d in (0, 1, 9, 17, 19, 33):
            for r, x in enumerate(states):
                y = bank.drive(x, "0"*(28+d), mask)
                bits = [r % 2] + [(y >> j) & 1 for j in taps[1:]]
                self.assertEqual(bank.decode(bits, d), r)
        with self.assertRaises(ValueError):
            bank.decode([0, 1], 34)

    def test_count(self):
        # Same three-stage stock and same packet reader. No imposed changes.
        for k, c in [(0, 1), (2, 0), (17, 1), (63, 0)]:
            row = bank.demo(k, c)
            hit = bank.observe(row, 6, 17400)
            self.assertEqual((hit.changed, hit.marker), (k, c))
            self.assertEqual(hit.tick, 16376+15*k)
            self.assertEqual(hit.delay, 0 if k % 2 else 3 if c else 5)
            self.assertEqual(len(hit.writes), 5)

    def test_boundaries(self):
        with self.assertRaises(ValueError):
            bank.initial(5, 0, 32, 1)
        with self.assertRaises(ValueError):
            bank.demo(-1, 1)
        with self.assertRaises(ValueError):
            bank.demo(64, 0)


if __name__ == "__main__":
    unittest.main()
