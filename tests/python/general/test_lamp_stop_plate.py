"""Report both Track displays and every stationary alarm tick."""
import unittest

from research.general.lamp_stop import plate
from research.general.rule30.rule30 import words
from research.track.spool.track_spool import X


class LampStopPlate(unittest.TestCase):
    def test_all_words_through_two(self):
        for word in words(2):
            info = plate.replay("10", word, periods=2)
            self.assertEqual(info.commands, 21*len(word)+4)
            self.assertEqual(info.live, "001" if "1" in word else "000")
            self.assertEqual(bool(info.hits), "1" not in word)
            self.assertEqual(bool(info.changed), not info.hits)

    def test_uneven_record(self):
        info = plate.replay("01", "001")
        self.assertEqual(info.substitution, (3*X[0]+X[1], 0))
        self.assertEqual(info.thinning, (2*X[0], 0))
        self.assertEqual(info.changed, (14493, 14510, 14527))

    def test_fresh_mark_controls_thinning(self):
        self.assertEqual(plate.causality("01", "001"), (10, 8))
        self.assertEqual(plate.causality("01", "01"), (6, 6))

    def test_early_change(self):
        for k in range(3):
            info = plate.replay("0101", "000", early=k)
            self.assertEqual(info.hits, (19677, 19694, 19711))
            self.assertEqual(info.changed, ())
        self.assertFalse(plate.replay("10", "001", early=1).hits)

    def test_equal_width_and_locality(self):
        for word in ("01", "101", "000"):
            before = plate.program("0101", word)
            for k, b in enumerate(word):
                other = word[:k]+str(1-int(b))+word[k+1:]
                after = plate.program("0101", other)
                self.assertEqual(len(before), len(after))
                changed = [i for i, (x, y) in enumerate(zip(before, after)) if x != y]
                self.assertTrue(changed)
                self.assertEqual({i // 29 for i in changed}, {k})

    def test_invalid(self):
        for payload, word in [("", "1"), ("100", "0"), ("01", "2")]:
            with self.assertRaises(ValueError):
                plate.program(payload, word)
        with self.assertRaises(ValueError):
            plate.replay("01", "10", early=1)


if __name__ == "__main__":
    unittest.main()
