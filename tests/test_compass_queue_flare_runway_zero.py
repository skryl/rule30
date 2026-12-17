import unittest

from research.compass_queue.flare_runway_zero import compass_queue_flare_runway_zero as zero
from research.general.orbits.orbits import sample


class RunwayZero(unittest.TestCase):
    def test_schedule(self):
        self.assertEqual([zero.timing(i) for i in range(5)], [0, 6, 54, 438, 3510])
        self.assertEqual(zero.split(""), (0, ""))
        self.assertEqual(zero.split("000"), (54, "0"))
        self.assertEqual(zero.split("0010"), (54, "10"))
        self.assertEqual(zero.split("000010"), (3510, "10"))
        with self.assertRaises(ValueError):
            zero.split("101")

    def test_boundary(self):
        for b, module in enumerate((zero.initial, zero.live)):
            for w in module.DATES:
                self.assertEqual(zero.encode(w, b), module.encode(w))
                if not w:
                    continue
                x = zero.encode("00"+w, b, "python")
                self.assertEqual((x.start, len(x.data)), (-2309, 2334))
                self.assertEqual(x, zero.encode("00"+w, b))
                windows = [(t, 78, 1) for t in range(54)] + [(54, 0, 79)]
                _, values = sample(x, windows, "python")
                self.assertEqual(values, ["0"]*54+[module.encode(w).data])

    def test_alarm(self):
        for b, module in enumerate((zero.initial, zero.live)):
            for w, hit in module.DATES.items():
                if w:
                    y = zero.replay("00"+w, b)
                    self.assertEqual(y.hits, () if hit is None else (54+hit,))

    def test_delayed(self):
        for b in (False, True):
            y = zero.replay("000010", b)
            self.assertEqual(y.hits, () if b else (30836,))
            self.assertEqual((y.cells, y.renewal), (144051, 3510))

    def test_edits(self):
        for b, module in enumerate((zero.initial, zero.live)):
            for w, edits in module.EDITS.items():
                for name, (tick, site) in edits.items():
                    y = zero.replay("00"+w, b, edit=name)
                    self.assertEqual(y.edit, (54+tick, site))
                    self.assertFalse(y.hits)
