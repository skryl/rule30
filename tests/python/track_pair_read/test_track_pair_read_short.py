import unittest

from research.compass_queue.overview.compass_queue import encode
from research.general.rule30.rule30 import Program, words
from research.track_pair_read.overview.track_pair_read import plan, read
from research.track_pair_read.overview.track_pair_read_clock import clock
from research.track_pair_read.overview.track_pair_read_four import Reader
from research.track_pair_read.overview.track_pair_read_serial import base, proposal
from research.track_pair_read.overview.track_pair_read_short import appointment, deadline, path, ray


class ShortTest(unittest.TestCase):
    def test_errors(self):
        p = Program(("",))
        for fn in (deadline, ray, path):
            with self.assertRaises(ValueError):
                fn(p, -1)

    def test_dates(self):
        for p in (Program(("",)), Program(("0",)), Program(("1",)),
                  Program(("100", "", "01", "", "1", "0", "0", "1"))):
            c = clock(p)
            for z in words(6):
                width = len(z)
                start = base(c.period, z)
                first = (144*start) << (4*width)
                self.assertEqual(ray(p, first), -2)
                self.assertEqual(ray(p, first-1), c.blank)
                self.assertEqual(ray(p, first+1), c.blank)
                h = proposal(z)
                trial = plan(p, h)
                if trial is None:
                    continue
                t, level = trial
                for i in (0, 1, 13, (8*c.period << level)-1):
                    e = start+i
                    before = first
                    for a in (False, True):
                        d = t//c.period+((3 if a else 7) << level)
                        u = appointment(width, e, d, a)
                        self.assertLess(before, u)
                        self.assertEqual(u%3, 2 if a else 1)
                        self.assertEqual((u-d) % (8 << level), 0)
                        self.assertEqual(ray(p, u), -3-i)
                        self.assertEqual(path(p, c.period*u), c.period*u-3-i)
                        self.assertEqual(ray(p, u-1), c.blank)
                        self.assertEqual(ray(p, u+1), c.blank)
                        self.assertLess(u*c.period, deadline(p, max(0, width-1)))
                        if width >= 2:
                            self.assertGreaterEqual(u*c.period, deadline(p, width-2))
                        before = u

    def test_uninterrupted_orbits(self):
        # Cross-check every single physical tick through the first trial
        # on two different inputs using the same calendar. No period skips.
        p = Program(("",))
        c = clock(p)
        rows = [encode(p, w) for w in ("", "1")]
        terminal = read(rows[0], c.period, 0, 0)
        self.assertEqual(terminal.pair, "10")
        target = c.period*appointment(0, base(c.period, "")+terminal.depth-1, 3, True)
        for row in rows:
            self.assertEqual(row.start+len(row.data), c.blank)
        # Bit zero denotes the eastmost one. Rule 30 in this orientation
        # depends only on bits with indices no larger than the output bit.
        mask = (1 << (8*c.period+c.blank+2))-1
        x, y = (int(row.data, 2) & mask for row in rows)
        left, right = Reader(), Reader()
        reported = []
        for t in range(target+c.period):
            shift = t+c.blank-path(p, t)
            if not 0 <= shift <= mask.bit_length():
                self.fail(f"address out of bounds at {t}")
            if left.read((x << 1 >> shift) & 1):
                reported.append(("empty", t))
            if right.read((y << 1 >> shift) & 1):
                reported.append(("one", t))
            x = (x ^ ((x << 1) | (x << 2))) & mask
            y = (y ^ ((y << 1) | (y << 2))) & mask
        self.assertEqual(reported, [("empty", target)])
