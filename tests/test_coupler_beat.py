import unittest

from research.coupler.beat.coupler_beat import MEDIUM, NOTE, bit, pin, prepare, recover, replay, veto
from research.general.orbits.orbits import sample


class BeatTests(unittest.TestCase):
    def test_ring(self):
        self.assertEqual(NOTE, "02020011")
        self.assertEqual(recover(), (80, MEDIUM))
        x = prepare()
        _, lines = sample(x, [(t, -79, 160) for t in range(9)])
        for t, line in enumerate(lines):
            self.assertEqual(line, "".join(str(bit(i+10*t)) for i in range(-80, 80)))
        self.assertEqual(replay(x, 64)[1:], (None, None))

    def test_suffix(self):
        for w in range(64):
            data = format(w, "06b")
            row = prepare(data, "010011")
            _, k, t = replay(row, 3)
            if data[0] == "0":
                self.assertEqual((k, t), (0, 8))
            else:
                self.assertNotEqual(k, 0)

    def test_diagnostic(self):
        for j in range(4):
            row = pin(3+80*j)
            k = 25*j
            self.assertEqual(replay(row, k+2)[1:], (k, 8*(k+1)))
            veto(row, k)
        with self.assertRaises(ValueError):
            veto(prepare(), 0)
        with self.assertRaises(ValueError):
            pin(1)
