import unittest

from research.penta.pitch.penta_pitch import Pitch
from research.penta.pitch_monitor.penta_pitch_monitor import arm_events, simulate
from research.penta.triad.penta_triad import TRANSFER


class Monitor(unittest.TestCase):
    def compare(self, prog, x, y, n):
        m = Pitch(prog)
        want = m.train(0, x, y, n)
        got = simulate(prog, 0, x, y, n)
        all_highs, alarms = [], []
        for (_, q, reports, new), r in zip(want, got, strict=True):
            self.assertEqual((q, new), (r.carry, r.admitted))
            self.assertEqual(r.alarms, tuple(9+21*m.D*(k+5) for k in reports))
            self.assertEqual(len(r.launches), len(new)+2*len(reports))
            all_highs.extend(r.launches)
            alarms.extend(r.alarms)
        self.assertEqual(all_highs, sorted(set(all_highs)))
        # Test coincidences across generation boundaries as well.
        events = list(arm_events(m.D, all_highs))
        self.assertEqual(alarms, sorted({a for a, _ in events} & {b for _, b in events}))
        return alarms

    def test_halt(self):
        for x in range(4):
            self.assertTrue(self.compare(TRANSFER, x, 1, 5*x+7))

    def test_repeat(self):
        self.assertTrue(self.compare((("halt",),), 0, 0, 5))

    def test_loop(self):
        self.assertFalse(self.compare((("incX", 0),), 0, 0, 10))
        self.assertFalse(self.compare((("decY", 0, 0),), 0, 2, 13))
