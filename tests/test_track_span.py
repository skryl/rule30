import unittest

from research.general.rule30.rule30 import words
from research.track.signal.track_signal import encode, trace
from research.track.span.track_span import age, answer, replay, scales, symbolic


class TrackSpanTests(unittest.TestCase):
    def test_command_paths(self):
        for p in words(3):
            if not p:
                continue
            for w in words(4):
                runs = symbolic(p, w, 160)
                src = trace(p, w, 160)
                previous = None
                for (a, head, d), (j, tape) in zip(runs, src, strict=True):
                    self.assertEqual(a, age(j, tape))
                    self.assertEqual(scales(a), (j, j+max(2, len(tape)+1)))
                    self.assertEqual(not tape or tape[0] == "1", head)
                    self.assertEqual(not tape, d is None)
                    if previous is not None:
                        self.assertEqual(previous, a)
                    previous = None if d is None else a+d

    def test_one_tap_matters(self):
        for j in range(10):
            x, y = (age(j, encode(bit)) for bit in "01")
            self.assertEqual(scales(x), scales(y))
            self.assertNotEqual(answer(*scales(x), True, "0"),
                                answer(*scales(y), False, "0"))

    def test_arbitrary_time_alias(self):
        old = age(0, encode("00100"))
        for j in (64, 97, 1000):
            a = age(j, "")
            self.assertGreater(a, old)
            self.assertIsNone(answer(*scales(a), True, "0"))
        with self.assertRaises(ValueError):
            scales(0)

    def test_physical_probes(self):
        for header in ("0", "1", "01", "10", "111"):
            self.assertEqual(replay(header)[1], 64)
        with self.assertRaises(ValueError):
            replay("")
