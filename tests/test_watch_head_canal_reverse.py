from research import REPO_ROOT
from fractions import Fraction
from pathlib import Path
from random import Random
from unittest import TestCase

from research.watch_head_canal.reverse import watch_head_canal_reverse as r
from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import Program


class Reverse(TestCase):
    def test_cycle(self):
        p = REPO_ROOT.joinpath("Rule30") / "WatchHeadCanalFrontierSync.lean"
        self.assertEqual(r.lean(), p.read_text())
        path, start = r.loop()
        self.assertEqual((start, len(path)), (4, 21))
        self.assertEqual(sum(x[1] for x in path[start:]), 147)

    def test_inverse(self):
        rng = Random(533)
        n = 2048
        signal = [int(r.WALL[i % 533]) for i in range(n+1)]
        signal[n] ^= 1
        drop = 0
        for s in range(180):
            phase = (-40*s) % 533
            self.assertLessEqual(17*drop, 147*s)
            self.assertEqual(signal[drop:n], [int(r.WALL[(i+phase) % 533]) for i in range(drop, n)])
            self.assertNotEqual(signal[n], int(r.WALL[(n+phase) % 533]))
            drop += r.reset((drop+phase) % 533)
            # Reconstruct an actual predecessor with arbitrary eastern neighbours.
            x = [rng.randrange(2), rng.randrange(2)]
            for z in signal:
                x.append(z ^ (x[-1] | x[-2]))
            self.assertEqual([x[i+2] ^ (x[i+1] | x[i]) for i in range(n+1)], signal)
            signal = x[2:]

    def test_bounds(self):
        for size in range(1, 60):
            self.assertEqual(r.enough(r.threshold(size)), size+1)
        self.assertEqual(r.threshold(1), Fraction(14713, 21853))
        self.assertEqual(r.enough(Fraction(2, 3)), 1)
        for rate in (0, Fraction(2, 3), r.threshold(1), Fraction(97, 100)):
            for word in ("", "1", "00111"):
                for start in (-317000, 25, 2000):
                    last = r.cutoff(word, start, 17, rate, 44)
                    tape = "1" + "0"*(r.enough(rate)-1)
                    for k in range(last+1, last+5):
                        for period in (1, 533, 1024):
                            age = period*(launch(3*k, tape)-launch(0, word))
                            east = start-577+age-Fraction(49980, 21853)*period*8**k
                            self.assertGreater(east, 17+44+int(rate*age))
        p = Program(("10", ""))
        self.assertTrue(r.search(p, 1, "10000", -10, 1, Fraction(2, 3)))
        self.assertFalse(r.search(p, 1, "", -10, 1, Fraction(2, 3)))
