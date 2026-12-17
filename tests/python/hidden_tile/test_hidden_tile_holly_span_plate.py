import os
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_span_plate.hidden_tile_holly_span_plate import replay
from research.general.orbits.orbits import EXE


class SpanValidationTests(unittest.TestCase):
    def test_errors(self):
        for bits, extra, flip in (("000", 3, None), ("?", 4, None), ("011", 4, 3)):
            with self.assertRaises(ValueError):
                replay(bits, extra=extra, flip=flip)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class SpanPlateTests(unittest.TestCase):
    @unittest.skipUnless(os.getenv("SPAN_FULL") == "1", "set SPAN_FULL=1 to scan the long words")
    def test_both_words(self):
        sample = replay("000")
        self.assertEqual(sample.plates, (209576,))
        self.assertEqual(sample.columns, sample.plates)
        temporary = replay("001")
        self.assertIn(965, temporary.ordinary)
        self.assertEqual(temporary.columns, ())
        self.assertEqual(temporary.plates, ())
        live = replay("011")
        self.assertEqual(live.ordinary+live.plates+live.columns, ())

    @unittest.skipUnless(os.getenv("SPAN_FULL") == "1", "set SPAN_FULL=1 for the three edits")
    def test_each_write(self):
        for i in range(3):
            result = replay(f"{4 >> i:03b}", flip=i)
            self.assertEqual(result.released, "000")
            self.assertEqual(result.plates, (209576,))
            self.assertEqual(result.columns, result.plates)


if __name__ == "__main__":
    unittest.main()
