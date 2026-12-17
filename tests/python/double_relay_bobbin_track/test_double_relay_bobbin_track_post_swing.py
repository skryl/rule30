from itertools import product
from unittest import TestCase

from research.double_relay_bobbin_track.post_swing.double_relay_bobbin_track_post_swing import alarms, replay, window
from research.quick_library.steer.quick_library_steer import strip


class TestSwing(TestCase):
    def test_wall_and_individual_differences(self):
        trace = [strip(-2-25*t, 3) for t in range(148)]
        self.assertEqual(list(alarms(trace)), [])
        for j in (1, 2):
            row = list(trace[-1])
            row[j] = str(1-int(row[j]))
            self.assertEqual(list(alarms(trace[:-1]+["".join(row)])), [147])

    def test_gate(self):
        for a, b in product((0, 1), repeat=2):
            self.assertEqual(replay(0, 0, a, b, backend="python")[1], 554 if a*b else None)
            self.assertEqual(replay(0, 0, a, b, force=1-a*b)[1], None if a*b else 554)

    def test_late(self):
        self.assertEqual(window(0, 4096), (4107, 5155))
        self.assertEqual(replay(0, 0, 1, 1, 4096)[1], 4107)
        self.assertIsNone(replay(0, 0, 1, 1, 4096, force=0)[1])
        self.assertGreaterEqual(replay(0, 1, 0, 1, 777, force=1)[1], 788)

    def test_domain(self):
        with self.assertRaises(ValueError):
            window(0, -1)
        with self.assertRaises(ValueError):
            replay(0, 0, 1, 0, force=2)
