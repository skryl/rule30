import unittest

from research.queue_dial.tri.queue_dial_tri import MASKS, replay, source, taps


class DialTriTest(unittest.TestCase):
    def test_source(self):
        results = [source(m) for m in MASKS]
        self.assertEqual([r.halt for r in results], [None, None, None, 117, None, 74, 118, 91])
        self.assertEqual([r.cycle for r in results], [18, 18, 18, None, 18, None, None, None])
        self.assertEqual(len({r.tick for r in results}), 8)
        for m, r in zip(MASKS, results, strict=True):
            self.assertEqual(r.halt is not None, m.count("1") >= 2)
            self.assertEqual(len(r.tape), 8)
            self.assertEqual(len(r.generated), 9)
        with self.assertRaises(ValueError):
            source("0001")

    def test_ray(self):
        taps()

    def test_local(self):
        replay()
        self.assertEqual(replay("python"), "python")
