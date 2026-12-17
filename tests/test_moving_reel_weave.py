import itertools
import unittest

from research.moving_reel.weave.moving_reel_weave import records, replay, trace
from research.general.orbits.orbits import EXE


class WeaveTests(unittest.TestCase):
    def test_tiny(self):
        for size in range(3):
            words = ["".join(u) for u in itertools.product("01", repeat=size)]
            lengths = set()
            for x, y in itertools.product(words, repeat=2):
                lengths.add(len(records(x, y)))
                trial = replay(x, y, "python", source=True)
                self.assertEqual(trial.first is None, x == y)
                if x != y:
                    self.assertEqual(trial.switched+3, trial.first)
                    self.assertIsNone(trial.vetoed)
            self.assertEqual(len(lengths), 1)

    def test_raw(self):
        pairs, t = trace("010", "011")
        self.assertIsNotNone(t)
        self.assertEqual([p.write for p, _ in pairs], [4, 3, 1])
        self.assertEqual([p.appended for p, _ in pairs], [(1,), (0,), (3,)])
        self.assertEqual([q.write for _, q in pairs], [4, 1, 0])
        self.assertEqual([q.appended for _, q in pairs], [(1,), (1,), ()])

    def test_full(self):
        self.assertEqual(replay("10", "11", full=True), replay("10", "11"))

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_far(self):
        x = "01"*10
        self.assertIsNone(replay(x, x).first)
        self.assertEqual(replay(x, x[:-1]+"0").first, 3194)
        self.assertEqual(replay(x, "1"+x[1:]).first, 477)

    def test_invalid(self):
        for y in ("", "3"):
            with self.assertRaises(ValueError):
                records("0", y)
