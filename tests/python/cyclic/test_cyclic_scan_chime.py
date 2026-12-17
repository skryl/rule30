import unittest

from research.cyclic.scan_chime.cyclic_scan_chime import marked_pass, observe, prepare, replay
from research.hidden_tile.difference.hidden_tile_difference import PIN
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class ChimeTest(unittest.TestCase):
    def test_empty_and_invalid(self):
        self.assertIsNone(replay("", backend="python").first)
        with self.assertRaises(ValueError):
            observe("0", -1)
        with self.assertRaises(ValueError):
            replay("012")

    def test_tag_source(self):
        for w in words(6):
            first = marked_pass(w, len(w).bit_length()+1)
            self.assertEqual(first is None, 2*w.count("1") == len(w))
        self.assertEqual(marked_pass("111110", 4), 2)

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_all_three_outcomes(self):
        for v, t in (("00", 29783), ("01", None), ("10", None), ("11", 32485)):
            r = replay(v)
            self.assertEqual(r.first, t)
            self.assertEqual(r.received, None if t is None else t+8)
            self.assertEqual(r.spatial, None if t is None else t+1)
        p = prepare("0011")
        q = prepare("0111")
        self.assertEqual((p.start, p.left, p.right), (q.start, q.left, q.right))
        diff = [p.start+i for i, (a, b) in enumerate(zip(p.data, q.data)) if a != b]
        self.assertTrue(diff)
        d = 90+2280*4
        self.assertTrue(all(d-2*16560 <= j < d-16560 for j in diff))

    @unittest.skipUnless(EXE.is_file() and PIN.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_threshold_edges(self):
        for w in words(2):
            for k in range(len(w)+2):
                r = observe(w, k, extra=0)
                self.assertEqual(r.first is None, w.count("1") == k)
        for w in ("1010", "0010", "1011", "111110", "001101"):
            z = replay(w)
            self.assertEqual(z.first is None, marked_pass(w, 4) is None)


if __name__ == "__main__":
    unittest.main()
