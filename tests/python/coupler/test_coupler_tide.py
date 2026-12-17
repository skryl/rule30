import unittest

from research.coupler.tide.coupler_tide import check, encode, plan, ray, tape, verify
from research.quick_stop.binary.quick_stop_binary import age


class TideTests(unittest.TestCase):
    def test_generated(self):
        for n in (0, 1, 2, 3, 7, 24, 41):
            last, finish = check(n)
            self.assertEqual((last.step, finish.step), (6*n+3, 6*n+4))
            self.assertEqual(tape(n, False), tape(n, True)+"0")
            self.assertEqual(age(0, tape(n, False))-age(0, tape(n, True)),
                             1 << last.offset)
            self.assertEqual(last.front(last.due), last.pin-17)
            self.assertEqual(finish.front(finish.due), finish.pin-17)

    def test_calibration(self):
        for n in range(3):
            for empty in (False, True):
                self.assertNotEqual(ray(n, empty, True), ray(n, empty, False))

    def test_shortest(self):
        for empty, due, end in ((False, 517, 108367), (True, 781, 163543)):
            s = plan(0, empty)
            self.assertEqual((s.due, s.alarm), (due, end))
            self.assertEqual(s.pin, 159+104*due)

    def test_materialize(self):
        for empty in (False, True):
            s = plan(0, empty)
            a, b = [encode(0, empty, value) for value in (True, False)]
            self.assertEqual((a.start, a.left, a.right), (b.start, b.left, b.right))
            self.assertEqual(len(a.data), len(b.data))
            stop = s.front(0)-a.start
            self.assertEqual(a.data[:stop], b.data[:stop])
            self.assertNotEqual(a.data, b.data)
            for active in (False, True):
                _, width, key = verify(0, empty, active)
                self.assertEqual(width, len(a.data))
                self.assertEqual(key[-1], str(int(active)))

    def test_size(self):
        with self.assertRaises(ValueError):
            plan(-1, False)


if __name__ == "__main__":
    unittest.main()
