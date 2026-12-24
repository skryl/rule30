"""First-record timing and chained physical operations."""
import unittest
from itertools import product

from research.coupler.stripe_select import coupler_stripe_select_mailbox as box
from research.general.orbits.orbits import sample


class MailboxTests(unittest.TestCase):
    def test_raw(self):
        for a, b, c, d, e in product(range(2), repeat=5):
            row = box.initial(a, b, [None, (c, d, e)])
            _, bits = sample(row, [(0, -104, 4), (0, -88, 4), (0, 0, 7)], "python")
            self.assertEqual(list(bits), [f"1{e}{d}{c}", "0000", f"11010{a}{b}"])

    def test_logic(self):
        for a, b, c, d, e in product(range(2), repeat=5):
            q = (1-a) & b
            _, out = box.replay(a, b, [None, (c, d, e)], "python")
            self.assertEqual(out, (65, q ^ c, e ^ ((1-q) | d), d ^ q ^ c))

    def test_scan(self):
        for a, b in product(range(2), repeat=2):
            self.assertIsNone(box.replay(a, b, [None]*100)[1])
            earlier = (0, 0, 0)
            self.assertEqual(box.replay(a, b, [None]*31+[earlier])[1],
                             box.replay(a, b, [None]*31+[earlier, (1, 1, 1)])[1])

    def test_delay(self):
        for i in (0, 1, 3, 6, 34, 125, 512):
            _, out = box.replay(0, 1, [None]*i+[(1, 0, 1)])
            self.assertEqual(out, (57+8*i, 0, 1, 0))


if __name__ == "__main__":
    unittest.main()
