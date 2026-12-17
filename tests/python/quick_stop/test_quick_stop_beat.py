import unittest
from itertools import product

from research.quick_stop.beat.quick_stop_beat import Result, commands, phase, replay, seed, validate


class BeatTests(unittest.TestCase):
    def test_commands(self):
        validate("python")
        self.assertEqual(seed() ^ seed("loop"), 1 << 79)
        self.assertEqual(seed() ^ seed("zero"), 1 << 72)
        self.assertEqual(replay(backend="python"),
                         Result("active", (), "100", "100", 880, 923, None))
        self.assertIsNone(replay("loop").stop)
        self.assertEqual(replay("zero").quiet_from, 462)

    def test_ordinary_then_terminal(self):
        self.assertEqual(replay(interrupt=True).changes, ((4, 77),))
        self.assertIsNone(replay(interrupt=True).stop)
        self.assertIsNone(replay(miss=True).stop)
        for miss in (False, True):
            for digits in product("01", repeat=3):
                q = "".join(digits)
                r = replay(miss=miss, assign=q)
                self.assertEqual(r.quiet_from is None, q == "100")
                self.assertEqual(r.stop is not None, q == "100")
        rescue = replay(miss=True, assign="100")
        self.assertEqual(rescue.changes, ((22, 93), (154, 224)))
        self.assertEqual((rescue.warning, rescue.stop), (979, 1022))

    def test_productive(self):
        path = commands("loop", 180)
        self.assertEqual(len(path), 181)
        self.assertTrue(all("00" not in w and "1" in w for _, _, w in path))
        self.assertGreater(sum(w.startswith("1") for _, _, w in path), 90)

    def test_scope(self):
        with self.assertRaises(ValueError):
            replay("zero", miss=True)
        with self.assertRaises(ValueError):
            replay(assign="11")
        with self.assertRaises(ValueError):
            replay(interrupt=True, miss=True)
        with self.assertRaises(ValueError):
            phase([], 11)
