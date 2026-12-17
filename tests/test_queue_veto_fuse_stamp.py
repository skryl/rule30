import unittest

from research.general.rule30.rule30 import words
from research.track.signal.track_signal import encode, trace
from research.track.span.track_span import age


class StampTests(unittest.TestCase):
    def test_generated_dates(self):
        for p in (*words(2), "00100"):
            if not p:
                continue
            seen = set()
            for w in words(5):
                origin = age(0, encode(w))
                for j, tape in trace(p, w, 80):
                    if j < 8*len(w):
                        continue
                    tick = age(j, tape)+(1 << j)-origin
                    self.assertNotIn(tick, seen)
                    seen.add(tick)

    def test_initial_alias(self):
        def date(w):
            i, tape = list(trace("00100", w, 8))[-1]
            return age(i, tape)+(1 << i)-age(0, encode(w))

        self.assertEqual(date("00"), date("01"))
