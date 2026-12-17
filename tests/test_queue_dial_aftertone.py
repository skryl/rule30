import unittest

from research.general.orbits.orbits import EXE
from research.queue_dial.aftertone.queue_dial_aftertone import check


class Aftertone(unittest.TestCase):
    @unittest.skipUnless(EXE.is_file(), "large native light cones")
    def test_aliases(self):
        for modulus in (1, 2, 3, 16, 48):
            _, m, delta, count, slices, width = check(modulus)
            self.assertEqual((delta % m, count, slices, width), (0, 8, 32, 128))
