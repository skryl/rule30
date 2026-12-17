import unittest
from itertools import islice

from research.coupler.copy.coupler_copy import MARK, PERIOD, PROGRAM, check, receiver, source


class TestCopy(unittest.TestCase):
    def test_population(self):
        for n in (0, 1, 2, 5, 17):
            with self.subTest(n=n):
                missed, tick = check(n)
                self.assertEqual(missed, 3*n+1)
                self.assertEqual(tick, ((47 << (19+12*n))-8323) << 27)

    def test_clock(self):
        half = (len("".join(PROGRAM))+1)//2
        self.assertEqual(PERIOD, 1 << (half.bit_length()+half))
        self.assertEqual(check(0), (1, 3306213882200064))

    def test_literal_misses(self):
        for n in range(8):
            run = list(islice(source(n, 0), 20+12*n))
            self.assertEqual(run[:15], list(islice(source(0, 0), 15)))
            for j in range(15, 19+12*n, 4):
                self.assertEqual("".join(w[0] for _, w, _ in run[j:j+4]), MARK)
            self.assertTrue(all(a[2] < b[2] for a, b in zip(run, run[1:])))

    def test_replay(self):
        for links in (0, 1, 2, 5):
            for tail in ("0", "1", "01101001"):
                with self.subTest(links=links, tail=tail):
                    self.assertEqual(receiver(links, 0, tail)[1:], (72+129*links, 73+129*links))
                    self.assertEqual(receiver(links, 1, tail)[1:], (None, None))

    def test_reference(self):
        for bit in (0, 1):
            self.assertEqual(receiver(1, bit)[1:], receiver(1, bit, backend="python")[1:])
