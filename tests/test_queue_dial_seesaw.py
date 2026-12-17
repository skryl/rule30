import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.queue_dial.seesaw.queue_dial_seesaw import diagnose, medium, replay


class Seesaw(unittest.TestCase):
    def test_stable_medium(self):
        for change in (0, 1):
            self.assertTrue(medium(change, 3).endswith(medium(change, 2)))

    def test_receiver(self):
        for a, b in product(range(2), repeat=2):
            outcomes = diagnose(0, a, b)
            self.assertEqual([int(u) for u, _ in outcomes],
                             [(a ^ d) & (b ^ e) for d, e in product(range(2), repeat=2)])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "large native cones")
    def test_repeated(self):
        for a, b in product(range(2), repeat=2):
            self.assertEqual(replay(0, a, b, 30)[1:], (str(a)*30, str(a*b)*30))
            self.assertEqual(replay(1, a, b, 30)[1:],
                             (f"{a}{a^b}"*15, f"{a*b}{(a^b)*b}"*15))
            diagnose(1, a, b, 29)
