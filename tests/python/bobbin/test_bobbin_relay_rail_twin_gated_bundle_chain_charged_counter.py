"""Check the charged compiler bounds without materializing the long period."""

from itertools import product
from unittest import TestCase, main

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_charged import bank


def width(d):
    return 3*d*d+3*d+2


class TestChargedCounter(TestCase):
    def test_interpreter_period(self):
        d = 6*719
        self.assertEqual(width(d), 55_844_732)
        self.assertEqual(45279*width(d)*(2*d), 21_816_705_755_327_184)

    def test_room(self):
        for labels in (1, 2, 7, 719):
            d = 6*labels
            for f in (2, 3, 6, 12, 18):
                a = f*labels
                lines = ((a, a-1),)*d
                self.assertLess(max(bank(lines)), width(d))
            self.assertLess(max(bank((None,)*d)), width(d))

    def test_prime_transitions(self):
        # Independent check of the five nonhalting slopes. Address p and
        # destination t are independent of the counter exponents.
        for labels in (1, 3, 7):
            d = 6*labels
            for p, t, x, y in product(range(labels), range(labels), range(4), range(4)):
                n = 2**x*3**y
                q, r = divmod(labels*n+p, d)
                digit = r//labels
                cases = [
                    (12, 2*digit, 2*n),
                    (18, 3*digit, 3*n),
                    (3, digit//2, n//2) if x else (6, digit, n),
                    (2, digit//3, n//3) if y else (6, digit, n),
                ]
                for f, u, result in cases:
                    a, b = f*labels, u*labels+t
                    self.assertEqual(a*q+b, result*labels+t)
                    self.assertLess(d*(b+1)-r-1, width(d))


if __name__ == "__main__":
    main()
