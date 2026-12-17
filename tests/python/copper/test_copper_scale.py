from itertools import product
from unittest import TestCase

from research.copper.scale.copper_scale import appointment, geometry, inspect
from research.double_relay_bobbin_track.mirror.double_relay_bobbin_track_mirror import input_word
from research.track.beacon.track_beacon import distance, walk


class TestScale(TestCase):
    def test_unsorted_complete_counter_grid(self):
        for x, y in product(range(8), repeat=2):
            w = input_word(x, y)
            q, high = inspect(w)
            self.assertEqual((q.smaller, q.larger), tuple(sorted((x, y))))
            self.assertEqual(q, geometry(8*input_word(y, x).bits))
            self.assertEqual(q.command % 8, 5)
            self.assertGreater(q.command, 8*w.bits)
            self.assertEqual(high, int(x <= y))

    def test_very_large_compiled_words(self):
        for x, y in ((67, 67), (0, 129), (129, 0), (81, 82), (82, 81)):
            q, high = inspect(input_word(x, y))
            self.assertEqual((q.smaller, q.larger), tuple(sorted((x, y))))
            self.assertEqual(high, int(x <= y))

    def test_width_rejection(self):
        width = 8*input_word(1, 0).bits
        with self.assertRaises(ValueError):
            geometry(width+1)

    def test_zero_and_nonzero_gaps(self):
        for k in range(3, 10):
            pos = distance(k+1)
            state, series = 3, []
            for _ in range(4 << k):
                series.append(state >> pos & 1)
                state = walk(state, 1)

            def f(t):
                return series[t % len(series)]

            for d in range(-(1 << k), (1 << k)+1):
                ages = ((2 << k)+d, 2 << k)
                start = (1 << (2*k+7))+d
                t = appointment(f, k, ages, start)
                self.assertGreaterEqual(t, start)
                self.assertEqual(f(ages[1]+t), 1)
                if d:
                    self.assertEqual(f(ages[0]+t), 0)
