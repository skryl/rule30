import unittest

from research.flare.bobbin_prefix.flare_bobbin_prefix import PRESETS, check, replay
from research.general.rule30.rule30 import words


class BobbinPrefix(unittest.TestCase):
    def test_arbitrary_east(self):
        self.assertEqual(check("11"), (5, 32, 5))
        self.assertEqual(check("00000"), (3, 26, 2))

    def test_all_targets(self):
        for prefix in PRESETS:
            for target in words(4):
                x = replay(1, prefix, target)
                self.assertEqual(x.first_00_end, None if prefix == "11" else 131)

    def test_opposite_outcomes(self):
        for prefix in PRESETS:
            for n in (0, 13):
                for engine in ("auto", "python"):
                    for target in ("", "001000"):
                        x = replay(n, prefix, target, backend=engine)
                        if prefix == "11":
                            self.assertIsNone(x.upper)
                            self.assertIsNone(x.first_00_end)
                        else:
                            self.assertEqual((x.upper, x.lower), (49, 75))
                            self.assertEqual(x.first_00_end, 105+26*n)
