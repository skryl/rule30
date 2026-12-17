from unittest import TestCase
from unittest.mock import patch

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import LimitError, Stream
from research.two_six.valve.two_six_valve import Resume, install, snapshot
from research.two_six.valve_cursor.two_six_valve_cursor import load
from research.two_six.valve_grid.two_six_valve_grid import alarm, block, control, count, issue, stamp, window


class SixValveGridTest(TestCase):
    def test_geometry(self):
        for size in range(1, 17):
            table = (("incX", 0),)*(size-1)+(("halt",),)
            for pc in range(size):
                letters = block(table, pc)
                self.assertEqual(len(letters), size+2)
                self.assertEqual(letters[:2], (6, int(pc == size-1)))
                self.assertEqual(letters[2:], (0,)*(size-1-pc)+(6,)*(pc+1))
            for width in range(1, 7):
                i = width+size
                for n in range(100):
                    self.assertEqual(count(size, width+size, width, n), i)
                    i += len(letters)+width+n+1

    def test_control_on_physical_orbits(self):
        for op, tick, d, bit in [(("incX", 0), 2468233, 36, 0), (("halt",), 1741355, 31, 1)]:
            seed, t = install((op,), State(0, 0, 0))
            s = Stream(seed)
            c = load(s, t)
            with patch.object(Stream, "header", side_effect=AssertionError), \
                    patch.object(Stream, "payload", side_effect=AssertionError):
                h = control(c)
            self.assertEqual((h.time, h.end, h.distance, h.bit), (tick, 19, d, bit))
            self.assertEqual(alarm(c, 0), 13)
            self.assertEqual(alarm(c, 1), 28)
            self.assertEqual(window(c, 0), (4718592, 301989888))
            self.assertIsNone(stamp(c, tick))
            self.assertEqual(stamp(c, tick, True), 0)
            self.assertEqual(window(c, 0, True), (73728, 4718592))
            for n in range(24):
                left, right = window(c, n)
                early, last = window(c, n, True)
                self.assertLessEqual(last, left)
                self.assertLess(right, window(c, n+1, True)[0])
                self.assertEqual(stamp(c, early, True), n)
                self.assertEqual(stamp(c, last-1, True), n)
                self.assertIsNone(stamp(c, last, True))
                self.assertEqual(stamp(c, left), n)
                self.assertEqual(stamp(c, right-1), n)
                self.assertIsNone(stamp(c, left-1))
                self.assertIsNone(stamp(c, right))
            self.assertEqual(h.board, snapshot(s, tick))
            self.assertEqual(s.orbit.distance(13), d)
            self.assertEqual(s.orbit.digit(tick, 13), bit)
            self.assertEqual(s.orbit.digit(tick+(1 << 13), 13), 1-bit)
            self.assertEqual(Resume(h.board).payload(0, c.offset), (6, 1, 6, bit, 6))
            with self.assertRaises(LimitError):
                control(c, 21)
            with self.assertRaises(LimitError):
                issue(c, 27)

    def test_invalid_geometry(self):
        for a in [(0, 2, 1, 1), (1, 1, 1, 1), (1, 2, 0, 1), (1, 2, 1, -1)]:
            with self.assertRaises(ValueError):
                count(*a)
        with self.assertRaises(ValueError):
            block((("halt",),), -1)
