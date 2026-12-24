"""Physical replay of the terminal parity plate."""

from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity as parity


class ParityTests(unittest.TestCase):
    def test_exteriors_and_pins(self):
        x, y = (parity.initial(0, parity.paired(1, 0, p, 1)) for p in (0, 1))
        self.assertEqual(x.start, 1 - 22 - 1958*6 - 51)
        self.assertEqual([i for i in range(x.start, 1) if x[i] != y[i]], [-1158, -1157])
        for z in range(x.start - 120, x.start):
            self.assertEqual(x[z], int(z % 2 == 0))
        self.assertEqual(x[1], 0)

    def test_empty(self):
        for b in (0, 1):
            _, got = parity.observe(b, (), backend="python")
            self.assertEqual(got, parity.expected(0, 0, b))

    def test_common_coordinates(self):
        for h, p, b in product(range(2), repeat=3):
            _, got = parity.observe(0, parity.paired(0, h, p, b))
            self.assertEqual(got, parity.expected(4, 2+p, b))
            self.assertEqual((got.date, got.site), (5527, -2370))

    def test_debit(self):
        # The count starts at zero, rises to one, holds, then returns to zero.
        _, got = parity.observe(1, ("01", "00", "11"))
        self.assertEqual(got, parity.expected(3, 0, 1))
        with self.assertRaisesRegex(ValueError, "underflow"):
            parity.observe(1, ("01", "00", "11", "11"))

    def test_arbitrary_bits(self):
        for digits in product(range(2), repeat=3):
            word = tuple(f"0{v}" for v in digits) + ("01",)
            _, got = parity.observe(0, word)
            self.assertEqual(got, parity.expected(4, 1 + sum(digits), 0))
            self.assertEqual(int(got.repaired[1]), digits.count(0) % 2)

    def test_reference(self):
        word = parity.paired(0, 1, 1, 0)
        _, got = parity.observe(1, word, backend="python")
        self.assertEqual(got, parity.expected(4, 3, 0))


if __name__ == "__main__":
    unittest.main()
