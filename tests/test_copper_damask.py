from itertools import product
from unittest import TestCase

from research.copper.damask.copper_damask import TWIST, replay, trial


class TestDamask(TestCase):
    def test_gated_queries(self):
        for lane, word, parity, carry in product(range(2), TWIST, range(2), range(2)):
            _, (answer, held) = trial(lane, word, parity, carry)
            self.assertEqual(answer, word[parity] if lane == carry else "0")
            self.assertEqual(held, str(carry))

    def test_gather(self):
        for address, edit in product(range(2), (False, True)):
            _, (a, b, original, answer, held) = replay(address, 0, 1, "01", edit=edit)
            self.assertEqual((a, b, original), ("0", str(address), str(address)))
            self.assertEqual(held, str(address ^ edit))
            self.assertEqual(answer, held)
