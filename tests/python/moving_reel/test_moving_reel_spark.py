import itertools
import unittest

from research.moving_reel.spark.moving_reel_spark import records, replay, trace
from research.general.orbits.orbits import EXE


class SparkTests(unittest.TestCase):
    def test_small(self):
        for size in range(4):
            lengths = set()
            for word in itertools.product("01", repeat=size):
                bits = "".join(word)
                lengths.add(len(records(bits)))
                trial = replay(bits, "python", source=True)
                self.assertEqual(trial.first is None, bits.count("1") < 2)
                self.assertEqual(len(trial.edited), min(2, bits.count("1")))
            self.assertEqual(len(lengths), 1)

    def test_ordinary(self):
        commands, blank = trace("101")
        self.assertIsNotNone(blank)
        self.assertEqual([p.residue for p, _ in commands], [2, 1, 1])
        self.assertEqual([q.residue for _, q in commands], [2, 2, 3])
        self.assertEqual([q.appended for _, q in commands], [(1,), (1,), ()])

    def test_cropped(self):
        self.assertEqual(replay("101", full=True), replay("101"))

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_persist(self):
        bits = "0"*19+"1"+"0"*43
        self.assertEqual(replay(bits).states, "0"*20+"1"*44)
        t = replay(bits+"10011")
        self.assertEqual(t.first, 9486)
        self.assertEqual(t.edited, (3194, None))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            records("2")
