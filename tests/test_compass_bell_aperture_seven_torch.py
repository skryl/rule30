import unittest

from research.compass_bell.seven_torch.compass_bell_aperture_seven_torch import (
    blocks, controller, encode, replay, source, stream,
)
from research.general.orbits.orbits import EXE


class AutonomousCommands(unittest.TestCase):
    def test_same_controller(self):
        words = ["00", "01", "10", "11"]
        left = controller(2, 1, 4)
        self.assertEqual(len({stream(s) for s in words}), 4)
        for w in words:
            row = encode(w, 1, 4)
            self.assertEqual(row.data, left+stream(w))
            self.assertEqual(row.start, 1-len(left))
            self.assertEqual(row.right, "011110111010110")

    def test_unmodified_trace(self):
        for word in ("", "0", "1", "00", "01", "10", "11"):
            out = replay(word, 1, 4)
            self.assertEqual(out.first is not None, word.count("1") != 1)
            self.assertEqual(out.phases, tuple((27, 375) if x == "1" else (42, 390)
                                               for x in word))

    @unittest.skipUnless(EXE.is_file(), "larger command matrix uses the orbit runner")
    def test_all_controls(self):
        for k in range(4):
            for gate in (0, 2, 4, 6):
                for word in ("00", "01", "10", "11"):
                    out = replay(word, k, gate)
                    count = word.count("1")
                    if count > k:
                        self.assertEqual(out.first, 70*blocks(2)-84*count)
                    else:
                        self.assertEqual(out.first is not None,
                                         bool(gate & (2 if count == k else 4)))

    @unittest.skipUnless(EXE.is_file(), "larger command matrix uses the orbit runner")
    def test_source_and_later_positions(self):
        for word in ("0001", "1010", "1101"):
            u = replay(word, 2, 4)
            self.assertEqual(u.first is None, word.count("1") == 2)
        a, x = source("01", 1, 4)
        b, y = source("10", 1, 4)
        self.assertEqual(a, b)
        self.assertNotEqual(x, y)
        self.assertEqual([v >> 1 for v in x], [v >> 1 for v in y])


if __name__ == "__main__":
    unittest.main()
