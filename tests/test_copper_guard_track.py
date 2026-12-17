import unittest

from research.copper_guard.track.copper_guard_track import controller, replay


class TrackGuard(unittest.TestCase):
    def test_width_selected(self):
        for bit in "01":
            w = "10"*1024+bit+"0"*3071
            result = replay("10110", w)
            self.assertEqual(result.rank, 204708)
            self.assertEqual(result.chosen, bit)
            self.assertEqual(len(result.reads), 12)
            if bit == "0":
                self.assertEqual(result.first_empty, 204832)
                self.assertIsNone(result.repeat)
            else:
                self.assertEqual(result.repeat, 205048)
                self.assertIsNone(result.first_empty)

    def test_free_letters(self):
        for n in range(4):
            for s in range(4):
                p = "0"*(2 << s)+"1"+"1"*((3 << s)-1)
                for bit in "01":
                    w = "1"*(2 << n)+bit+"1"*((3 << n)-1)
                    result = replay(p, w)
                    self.assertEqual(result.chosen, bit)
                    self.assertEqual(result.first_empty is None, bit == "1")

    def test_registers(self):
        self.assertEqual(controller("11001")[1:], (3, "00001"))
        self.assertEqual(controller("00101")[1:], (0, "00110"))

    def test_promises(self):
        for p, w in [("1011", "01001"), ("00000", "01001"), ("10110", "")]:
            with self.assertRaises(ValueError):
                replay(p, w)
