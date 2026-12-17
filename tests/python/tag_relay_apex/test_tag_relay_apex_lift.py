import unittest

from research.tag_relay_apex.overview.tag_relay_apex_lift import ARRIVE, LAND, SITE, TICKS, controls, replay, supply


class LandingTests(unittest.TestCase):
    def test_permutation(self):
        self.assertEqual(sorted(ARRIVE), list(range(16)))
        self.assertEqual(sum(d for _, _, d in LAND), TICKS)
        self.assertEqual(sum(d-w for _, w, d in LAND), SITE)

    def test_suffix(self):
        for target in ("", "1", "10101100"*11):
            west = supply(target, "python")
            self.assertEqual(len(west), len(target)+TICKS-SITE)
            self.assertTrue(west.endswith(controls()[0]))

    def test_all_messages(self):
        for i in range(16):
            for tail in ("0", "01110110"):
                self.assertEqual(replay(i, "101101000011"*4, right=tail)[1], ARRIVE[i])


if __name__ == "__main__":
    unittest.main()
