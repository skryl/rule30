import unittest

from research.cyclic.scan_chime_fork.cyclic_scan_chime_fork import compare, replay
from research.hidden_tile.difference.hidden_tile_difference import PIN
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class ForkTest(unittest.TestCase):
    def test_python_and_invalid(self):
        result = replay("", backend="python")
        self.assertEqual((result.raw, result.original, result.edited), ("0", None, 1259))
        for word, k in (("2", 0), ("", -1)):
            with self.assertRaises(ValueError):
                compare(word, k)
        with self.assertRaises(ValueError):
            replay("", extra=-1)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_rise(self):
        for w, times in (("00", (29783, 29783)), ("01", (None, 32471)),
                         ("10", (None, 32471)), ("11", (32485, None))):
            f = replay(w)
            self.assertEqual((f.original, f.edited), times)
            self.assertEqual(f.tick, 32473)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
    def test_every_cut(self):
        for w in words(2):
            for k in range(len(w)+2):
                f = compare(w, k, extra=0)
                self.assertEqual(f.original is None, w.count("1") == k)
                self.assertEqual(f.edited is None, w.count("1") > k)
                if w.count("1") >= k:
                    self.assertEqual(f.raw, str(int(w.count("1") > k)))


if __name__ == "__main__":
    unittest.main()
