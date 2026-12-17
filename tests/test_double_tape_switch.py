import unittest

from research.double_tape.overview import double_tape as tape
from research.double_tape.switch.double_tape_switch import rolling
from research.general.orbits.orbits import sample


class Switch(unittest.TestCase):
    def test_rollover(self):
        got = rolling(0, 10, 2, 2)
        self.assertEqual([e.c for e in got], [2, 1, 0, 3, 2, 1, 0, 3, 2, 1, 0])
        self.assertEqual([e.b for e in got], list(range(10, -1, -1)))
        self.assertTrue(all(e.reference == e.actual for e in got[:-1]))
        self.assertEqual(got[-1].write, 1)
        self.assertEqual(got[-1].reference[1:], got[-1].actual[1:])

    def test_independent_control(self):
        for c in (0, 1, 2, 3):
            stop = rolling(1, 1, c, 2, saved=1)[1]
            keep = rolling(1, 2, c, 2, saved=1)[1]
            self.assertEqual(stop.parity, (c-1) % 2)
            self.assertEqual((keep.c, keep.reference), (stop.c, stop.reference))
            self.assertEqual((keep.zero, stop.zero), (0, 1))
            self.assertEqual(keep.write, keep.parity)
            self.assertNotEqual(keep.write, stop.write)
            self.assertEqual(keep.actual[1:], stop.actual[1:])

    def test_independent_cone(self):
        w = 9*8+9
        o = tape.dock(w)
        row = tape.triple(0, 2, 1, 3, spacing=w)
        bank = tape.taps(w, 3)
        t = 4040
        windows = [(t, o+t-5, 1), (t+1871, o+t+1870, 1)]
        windows.extend((t+1873, j+t+1873, 1) for j in bank.rays)
        raw = sample(row, windows, "python")[1]
        final = rolling(0, 2, 1, 3)[-1]
        self.assertEqual(final.c, 7)
        self.assertEqual(raw, ["1", "1", *map(str, final.actual)])
        self.assertEqual(final.write, 0)

    def test_first_flag(self):
        for c in (0, 1):
            first, = rolling(0, 0, c, 1)
            self.assertEqual((first.c, first.zero, first.write), (c, 1, 1-c))
        with self.assertRaises(ValueError):
            rolling(0, 0, 0, 0)


if __name__ == "__main__":
    unittest.main()
