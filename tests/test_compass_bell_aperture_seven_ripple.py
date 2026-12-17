import unittest

from research.compass_bell.seven_ripple.compass_bell_aperture_seven_ripple import installed, probe, replay
from research.compass_bell.seven_twist.compass_bell_aperture_seven_twist import encode, read_time
from research.general.orbits.orbits import EXE, first


class GeneratedBitEdits(unittest.TestCase):
    def test_one_probe(self):
        a, b = replay("I"), replay("*")
        self.assertEqual((a.states, b.states), ("00", "01"))
        self.assertIsNone(a.first)
        self.assertEqual(b.first, read_time(1)+6)
        self.assertEqual(a.probes[0][2:], (27, 27))
        self.assertEqual(b.probes[0][2:], (27, 42))

    @unittest.skipUnless(EXE.is_file(), "matrix of edited copies uses the orbit runner")
    def test_direct_cross_check(self):
        for word in ("0*I", "1*I", "0*X", "1*X", "1*0", "0*1"):
            i = word.index("*")
            out = replay(word)
            _, hit = first(encode(installed(word)), "01", out.last_tick,
                           flip=probe(len(word), i))
            self.assertEqual(out.first, hit)
            self.assertEqual(out.probes[0][2:], (27, 42) if word[0] == "0" else (42, 27))

    @unittest.skipUnless(EXE.is_file(), "longer copies use the orbit runner")
    def test_repeated_generated_controls(self):
        for word in ("IIII", "***I", "I**I", "I*I*", "****"):
            self.assertEqual(installed(word), "IIII")
            out = replay(word)
            self.assertEqual(len(out.probes), 4)
            self.assertEqual(out.first is not None, word.count("*") % 2 == 1)
        self.assertEqual(replay("****").states, "01010")
        self.assertEqual(replay("1**X*").states, "010101")
        self.assertIsNone(replay("1**X*", "X").first)


if __name__ == "__main__":
    unittest.main()
