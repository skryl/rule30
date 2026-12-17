import unittest

from research.queue_dial.sweep.queue_dial_sweep import aperture, compile_row, replay


class Sweep(unittest.TestCase):
    def test_aperture(self):
        self.assertEqual(aperture(), 4)

    def test_uniform(self):
        left = compile_row("00", 0, 4)
        right = compile_row("10", 0, 4)
        self.assertEqual(left[1:], right[1:])
        self.assertEqual(left[0].start, -327)
        self.assertEqual(len(left[0].data), len(right[0].data))
        self.assertNotEqual(left[0].data, right[0].data)
        self.assertRaises(ValueError, compile_row, "00", -1, 2)

    def test_veto(self):
        self.assertEqual(replay("0", 0, 3, probes=(-6, -5, 0, 1))[1:],
                         (2151, 4))
        self.assertEqual(replay("1", 0, 3)[1:], (None, 0))
