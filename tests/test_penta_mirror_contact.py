import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta.mirror.penta_mirror_contact import contact, possibilities


class ContactTest(unittest.TestCase):
    def test_forced(self):
        for a in (0, 1):
            for b in (0, 1):
                self.assertEqual([x for x, y in possibilities(a, b) if not y], [a ^ b])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build both fast runners")
    def test_pin(self):
        for b in (0, 1):
            e = contact(b)
            self.assertEqual(e.west, (1, 1))
            self.assertEqual(e.ordinary, (0, 0))
            self.assertEqual(e.desired, (b, 0))
            self.assertEqual(e.desired in possibilities(*e.west), not b)
