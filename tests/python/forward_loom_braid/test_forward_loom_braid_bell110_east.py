import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_braid.bell110_east.forward_loom_braid_bell110_east import board, check_strip, mux, replay, tape
from research.general.orbits.orbits import EXE


class Selector(unittest.TestCase):
    def test_mux(self):
        self.assertEqual([mux("".join(bits)) for bits in product("01", repeat=3)],
                         [0, 1, 0, 0, 0, 1, 1, 1])
        with self.assertRaises(ValueError):
            mux("123")


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs orbit_fast and preload_fast")
class Orbit(unittest.TestCase):
    def test_strip(self):
        check_strip()
        self.assertTrue(tape(3).endswith(tape(1)))

    def test_one_tape(self):
        a = board(3, east="100001")
        b = board(3, east="000001")
        self.assertEqual((a.start, a.data[:-6]), (b.start, b.data[:-6]))
        self.assertEqual(a.data[-5:], b.data[-5:])
        self.assertEqual(replay(3, east="001").first, 11400)
        self.assertEqual(replay(3).first, 21479)
        fire = replay(3, east="100001")
        self.assertEqual((fire.inputs, fire.gates, fire.first),
                         (("010", "010", "101"), (176, 176, 48), 31558))
        wait = replay(3, east="000001")
        self.assertEqual((wait.inputs, wait.gates, wait.first, wait.starts_checked),
                         (("010", "010", "100"), (176, 176, 176), None, 31559))

    def test_live_flip(self):
        self.assertEqual(replay(2, flip=(0, 8)).first, 11400)
        self.assertIsNone(replay(2, flip=(0, 10)).first)
        with self.assertRaises(ValueError):
            replay(2, east="001", flip=(1, 9))


if __name__ == "__main__":
    unittest.main()
