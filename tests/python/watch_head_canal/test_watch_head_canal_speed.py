from fractions import Fraction
from unittest import TestCase

from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import Program, words
from research.watch_head_canal.speed import watch_head_canal_speed as speed


class Speed(TestCase):
    def test_minimum(self):
        for n in range(1, 8):
            multipliers = [launch(0, "1"+v) for v in words(n-1) if len(v) == n-1]
            self.assertEqual(min(multipliers), speed.minimum(n))
            self.assertEqual(min(multipliers), launch(0, "1"+"0"*(n-1)))
        self.assertEqual([speed.threshold(i) for i in (1, 2, 3)],
                         [Fraction(3, 7), Fraction(35, 39), Fraction(291, 295)])

    def test_strict(self):
        for n in range(1, 80):
            self.assertEqual(speed.enough(speed.threshold(n)), n+1)
        self.assertEqual(speed.enough(Fraction(2, 5)), 1)
        self.assertEqual(speed.enough(Fraction(9, 10)), 3)

    def test_near(self):
        # Use the most optimistic possible position at each launch.
        for rate in (Fraction(0), Fraction(2, 5), Fraction(3, 7), Fraction(97, 100)):
            for word in ("1", "10", "11001", "0000111"):
                for start in (-317000, -19, 180):
                    last = speed.cutoff(word, start, 13, 1, rate, 18)
                    for k in range(last+1, last+5):
                        for P in (1, 7, 512):
                            tape = "1"+"0"*(speed.enough(rate)-1)
                            elapsed = P*(launch(3*k, tape)-launch(0, word))
                            x = start-13+elapsed-4*P*8**k
                            self.assertGreater(x, 1+18+int(rate*elapsed))

    def test_search(self):
        p = Program(("10", ""))
        args = -800559858, 533, 14, Fraction(2, 5)
        self.assertEqual(speed.cutoff("10000", *args), 10)
        self.assertTrue(speed.search(p, 1, "10000", *args))
        self.assertFalse(speed.search(p, 1, "100000", *args))

    def test_bad(self):
        for rate in (1, -1, 0.8):
            with self.assertRaises(ValueError):
                speed.enough(rate)
        with self.assertRaises(ValueError):
            speed.minimum(0)
