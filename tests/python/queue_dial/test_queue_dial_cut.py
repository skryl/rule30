import unittest

from research.compass_queue.overview.compass_queue import body
from research.general.rule30.rule30 import Program
from research.queue_dial.tint.queue_dial_tint import reference


def check_interval(test, base, prior, now, k, l):
    short, long = base*8**k, base*8**l
    a, b = now-short, now-long
    test.assertLess(prior, b)
    test.assertLess(b, a)
    test.assertEqual(reference(a+short, base), (0, False))
    test.assertLess(b+short, now)
    left = [reference(a+d, base) for d in range(1, 2*short)]
    right = [reference(b+d, base) for d in range(1, 2*short)]
    test.assertEqual(left, right)
    test.assertNotEqual(reference(a+2*short, base), reference(b+2*short, base))


class Cut(unittest.TestCase):
    def test_first_low_after_every_repeat(self):
        # The only high consumed is at phase zero. The other appendants
        # are never called, including the large fifth payload.
        p = Program(("10000", "10", "10000", "0", ""))
        for first in (2, 8):
            prior = 0
            for n, (phase, w) in enumerate(p.states("10000", 26)):
                now = (first//2)*8**n*(body(w)+2)
                if phase == 0:
                    self.assertEqual(w, "10000")
                if phase == 1:
                    self.assertEqual(w, "000010000")
                    for k in range(min(3, n-1)):
                        for l in range(k+1, n):
                            check_interval(self, first, prior, now, k, l)
                prior = now

    def test_no_appends(self):
        p = Program(("",))
        prior = 0
        for n, (_, w) in enumerate(p.states("000000", 6)):
            now = 8**n*(body(w)+2)
            if w:
                for k in range(n):
                    for l in range(k+1, n):
                        check_interval(self, 2, prior, now, k, l)
            prior = now
