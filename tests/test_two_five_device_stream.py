from unittest import TestCase

from research.general.orbits.orbits import cone
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_device_stream.two_five_device_stream import exterior, prefix


class Period(TestCase):
    def test_period(self):
        for pre, cycle, cutoff in [((), (140453,), 899), ((144107,), (140453,), 925),
                                   ((140453,), (144107,), 342)]:
            data = exterior(pre, cycle, limit=14000, backend="python")
            self.assertEqual((len(data.patch), len(data.period)), (cutoff, 12238))
            n = 128
            tape = pre+cycle*n
            first = prefix(tape, backend="python")
            self.assertEqual(cone(data.row(), first.start, 8), first.data)
            for s in range(5):
                row = data.row(s)
                t = 13*len(tape)
                lo = -19*len(tape)
                z = int(cone(row, lo, 8+t)[::-1], 2)
                for i, q in enumerate(tape):
                    j = -lo-19*i
                    self.assertEqual((z >> j) & 255, PACKETS[s])
                    self.assertEqual((z >> (j-19)) & ((1 << 19)-1), q)
                    s = (s+1) % 5 if q == 140453 else int(s == 3)
                    for _ in range(13):
                        z ^= (z >> 1) | (z >> 2)
                self.assertEqual(z & 255, PACKETS[s])

    def test_boundary(self):
        self.assertEqual(prefix([], 3).data, f"{PACKETS[3]:08b}"[::-1])
        with self.assertRaises(TimeoutError):
            exterior([], [140453], limit=5)
        with self.assertRaises(ValueError):
            exterior([140453], [])
        with self.assertRaises(ValueError):
            prefix([1 << 19])
