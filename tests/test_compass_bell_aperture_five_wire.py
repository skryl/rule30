from unittest import TestCase

from research.compass_bell.five_wire.compass_bell_aperture_five_wire import read, schedule, separated, wiring


class TestBellApertureFiveWire(TestCase):
    def test_clock(self):
        for n, (t, w) in enumerate(schedule(21)):
            self.assertEqual(t, 216*(21**n-1))
            self.assertEqual(5*w+480*n, 2*t)

    def test_empty(self):
        self.assertIsNone(read("", separated(""), backend="python").first)

    def test_signed(self):
        counts = wiring(2, guard=False, backend="python")
        self.assertEqual(counts[(0, 0)], 1422)
        self.assertEqual(counts[(0, 1)], 1321)
        self.assertEqual(counts[(1, 0)], 3435)
        self.assertEqual(counts[(1, 1)], 3396)
        self.assertEqual(counts["constant"], 123403)
