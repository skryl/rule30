from itertools import product
from random import Random
import unittest

from research.track_lyric.echo.track_lyric_echo import echoes, listen
from research.track_lyric.ferry.track_lyric_ferry import Ferry, Result

PAIRS = ("00", "01", "10", "11")


class Return(unittest.TestCase):
    def test_all_late_pulses(self):
        for n in range(1, 6):
            for seed, pairs in enumerate(product(PAIRS, repeat=n)):
                line = Ferry(30, seed)
                height = listen(echoes(pairs)).last//2
                line.reset()
                for i, pair in enumerate(pairs):
                    line.step(pair, i == n-1)
                for age in range(3*n+5):
                    if age >= 2*(n-1) and height:
                        self.assertEqual(line.live & 1, age == 3*height)
                    line.step()

    def test_no_saved_depth(self):
        line = Ferry(300)
        rng = Random(55)
        outcomes = set()
        for n in [12, 48, 24, 96, 12]:
            for _ in range(30):
                pairs = rng.choices(PAIRS, k=n)
                old = listen(echoes(pairs))
                if 3*old.last <= 4*n:
                    continue
                age = old.lag if old.alarm else 3*(old.last//2)
                self.assertEqual(line.visit(pairs), Result(age, old.alarm))
                self.assertEqual((line.age, line.last), (0, 0))
                outcomes.add(old.alarm)
        self.assertEqual(outcomes, {False, True})

    def test_empty(self):
        with self.assertRaises(ValueError):
            Ferry().visit([])


if __name__ == "__main__":
    unittest.main()
