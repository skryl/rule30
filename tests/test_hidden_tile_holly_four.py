import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_four.hidden_tile_holly_four import replay
from research.general.orbits.orbits import EXE


class FourTests(unittest.TestCase):
    def test_all_selectors(self):
        for target in range(16):
            for i in range(16):
                r = replay(i, target, cycles=0, turns=0, right="110010", backend="python")
                self.assertEqual(r.displays, (i,))
                self.assertEqual(r.packet, 4 if i == target else 7)

    def test_all_edits(self):
        for i in range(16):
            r = replay(i, 2, cycles=2, turns=0, flip=True, backend="python")
            self.assertEqual(r.displays, (2 if i == 1 else i,)*2)
            self.assertEqual(r.packet, 4 if i in (1, 2) else 7)

    def test_bad_arguments(self):
        for i, j, n, edit in ((16, 3, 1, False), (0, -1, 2, False), (1, 2, 0, True)):
            with self.assertRaises(ValueError):
                replay(i, j, cycles=n, flip=edit)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class FourReplayTests(unittest.TestCase):
    def test_alarm(self):
        a = replay(1, 2, cycles=2, right="01101")
        b = replay(1, 2, cycles=2, right="01101", flip=True, turns=2)
        self.assertEqual(a.starts, ())
        self.assertEqual(b.starts, (1654, 71191))


if __name__ == "__main__":
    unittest.main()
