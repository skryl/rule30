from itertools import product
from unittest import TestCase

from research.double_relay_bobbin_track.pulse_gap.double_relay_bobbin_track_pulse_gap import experiment, visits
from research.double_relay_bobbin_track.pulse_loop.double_relay_bobbin_track_pulse_loop import board, columns, decode, install, replay


class PeriodicTests(TestCase):
    def test_period_and_clock(self):
        for span, seam, repeat in ((18, 40, 1962), (20, 1500, 155)):
            w, p = columns(span)
            self.assertEqual((len(w), len(p)), (seam, repeat))
            row = install("10100101101", span=span, right="0100111")
            self.assertEqual(row.start, 1-seam)
            self.assertEqual(row.left, p)
            t = 2700
            trace, windows, _ = experiment(row, t)
            self.assertEqual([i for i, x in enumerate(windows) if x & 1 == 0],
                             [i for i in range(t+1) if i % span in (0, 8)])
            self.assertEqual([r.start for r in visits(trace)], list(range(0, t-9, span)))

    def test_ordinary(self):
        self.assertEqual([i for i in range(-200, 150) if board(0)[i] != board(1)[i]], [4])
        for a in (0, 1):
            col = "".join(str(y[0]) for y in board(a).cone(2, 2, 50))
            self.assertEqual(decode(col), (a, a, 1-a))
            self.assertEqual([v.last for v in visits(col)], [0, 26, 44] if a else [8, 18, 44])
            self.assertEqual(replay(a).generated[:3], (a, 1-a, a))

    def test_choices(self):
        for a, b, c in product((0, 1), repeat=3):
            for right in ("0", "1", "01101"):
                d = replay(a, b=b, c=c, right=right)
                self.assertEqual(d.decoded, (a, b, c))
                self.assertEqual(d.generated[:3], (a, 1-b, 1-c))
                self.assertEqual([v.data for v in d.reports[:3]], [b, c, 1-c])
                self.assertEqual([v.last for v in d.reports[:3]], [
                    0 if b else 8,
                    26 if not c or (a ^ b) else 18,
                    44 if c or a == b else 36,
                ])

    def test_adaptive_read(self):
        class Probe:
            def __init__(self, data):
                self.data = data
                self.used = []

            def __getitem__(self, t):
                self.used.append(t)
                return self.data[t]

        for a, b, c in product((0, 1), repeat=3):
            column, _, _ = experiment(board(a), 46, {0: b, 1: c})
            probe = Probe(column)
            self.assertEqual(decode(probe), (a, b, c))
            self.assertEqual(probe.used, [3, 21, 26 if c else 44])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            columns(17)
        with self.assertRaises(ValueError):
            board(2)
        with self.assertRaises(ValueError):
            replay(0, n=2)
