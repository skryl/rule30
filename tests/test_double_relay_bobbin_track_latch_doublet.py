from itertools import accumulate
import random
import unittest

from research.compass_queue.overview.compass_queue import body
from research.double_relay_bobbin_track.latch_doublet.double_relay_bobbin_track_latch_doublet import listen, pairs
from research.double_relay_bobbin_track.latch_order.double_relay_bobbin_track_latch_order import gaps
from research.track.origin.track_origin import initial
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.signal.track_signal import encode


class DoubletTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.yes = tuple(pairs("010", "00000", 440))
        cls.no = tuple(pairs("010", "00100", 440))

    def test_tape_times_and_order(self):
        p = latch("010")
        for stream, word in ((self.yes, "00000"), (self.no, "00100")):
            tape = encode(word)
            scale = 1 << (len(initial(p, tape).data)+2)
            actual = iter(stream)
            last = 0
            for k in range(441):
                if tape[0] == "1":
                    j, x, y = next(actual)
                    self.assertEqual(j, k)
                    self.assertLess(last, x)
                    self.assertEqual(x, 1+scale*(body(tape)+4))
                    self.assertEqual(y, 1+scale*(body(tape)+8))
                    last = y
                tape = tape[1:]+(p.rules[k % 8] if tape[0] == "1" else "")
                scale *= 8
            self.assertIsNone(next(actual, None))

    def test_one_complete_pair(self):
        for k, a, b in self.yes:
            if k < 200:
                continue
            for ref in self.yes[0][1:]:
                for amp in (1, 2):
                    dates = accumulate(((a-ref)*amp, (b-a)*(3-amp)), initial=77)
                    self.assertEqual(tuple(listen(dates)), (2,))

    def test_every_ninth(self):
        for stream, expected in ((self.yes, [200, 274, 360]), (self.no, [])):
            pulses = [(k, t) for i, (k, a, b) in enumerate(stream)
                      for t in ((a, b) if i % 9 == 0 else (b,))]
            self.assertEqual([pulses[i][0] for i in listen(t for _, t in pulses)], expected)

    def test_arbitrary_deletion(self):
        rng = random.Random(7767)
        for _ in range(200):
            source = (t for _, a, b in self.no for t in (a, b) if rng.randrange(3))
            measured = accumulate((g*rng.randint(43, 86) for g in gaps(source)), initial=33442)
            self.assertFalse(tuple(listen(measured)))

    def test_boundaries(self):
        for n in (1 << 13, 3 << 29):
            self.assertFalse(tuple(listen([0, n, n+1])))
        with self.assertRaises(ValueError):
            tuple(listen([2, 3, 3]))
