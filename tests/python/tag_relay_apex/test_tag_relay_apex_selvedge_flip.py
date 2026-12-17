"""An internal message switch and both rolling alarms on fixed tails."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.selvedge_flip.tag_relay_apex_selvedge_flip import replay


class Controls(unittest.TestCase):
    def test_invalid(self):
        for k, i, j in (((), 0, 0), ((1,), 0, 1), ((101,), 1, 0), ((2,), 16, 0)):
            self.assertRaises(ValueError, replay, k, i, j)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(),
                     "build orbit_fast and preload_fast to check complete programs")
class Physical(unittest.TestCase):
    def test_release(self):
        for i in (0, 4, 5, 11, 13, 15):
            a, b, changed = replay((0,), i, 0)
            self.assertEqual(2109 in a.hits, i == 5)
            self.assertEqual(2109 in b.hits, i == 5)
            self.assertEqual(18801 in a.hits, i == 11)
            self.assertEqual(18801 in b.hits, i in (0, 4, 13))
            self.assertEqual(changed, (18807,) if i in (0, 4, 11, 13) else ())

    def test_reuse(self):
        a, b, changed = replay((0, 0), 3, 0)
        self.assertEqual(a.phases, (3, 6, 8))
        self.assertEqual(b.phases, (3, 0, 2))
        self.assertEqual(changed, ())
        a, b, changed = replay((0, 0), 5, 1)
        self.assertEqual(a.hits, (2109, 35493))
        self.assertEqual(b.hits, (2109,))
        self.assertEqual(changed, (35499,))


if __name__ == "__main__":
    unittest.main()
