"""Direct clocks, finite-word preparation and physical edit checks."""
from itertools import product
import unittest

from research.forward.quarter.forward_quarter import Orbit, bit, drive, period, pick, report
from research.general.orbits.orbits import EXE
from research.general.ring_scan.ring_scan import bits, direct, push


class ForwardQuarter(unittest.TestCase):
    def test_absent_pulse(self):
        seen = set()
        for x in range(1024):
            pattern = []
            for _ in range(5):
                pattern.append(drive(x, 10))
                x = push(x)
            seen.add(tuple(pattern))
        self.assertNotIn((0, 0, 1, 0, 0), seen)
        self.assertEqual(len(seen), 27)

    def test_all_windows(self):
        lengths = set()
        for left, right in product(product(range(2), repeat=4), repeat=2):
            masks = [tuple(a ^ b for a, b in zip(row, row[1:])) for row in (left, right)]
            if not any(masks[0][j] != masks[1][j] and
                       sum(masks[masks[1][j]]) > 1 for j in (0, 2)):
                continue
            a, k, b = pick(left, right)
            self.assertEqual(pick(right, [1-v for v in left]), (a, k, b))
            self.assertEqual((left[b], right[b]), (right[a], 1-left[a]))
            self.assertNotEqual(masks[0][k], masks[1][k])
            self.assertIn(masks[0][k+1:b], ((), (1,), (0, 1)))
            self.assertEqual(masks[0][k+1:b], masks[1][k+1:b])
            lengths.add(b-a)
        self.assertEqual(lengths, {1, 2, 3})

    def test_all_reports(self):
        for x in range(32):
            u = 2
            j, d = report(x, u)
            self.assertEqual(report(x ^ (1 << u), u), (j, d))
            self.assertEqual(bit(x ^ direct(x, 5, d), j), bit(x, u))

    def test_literal_handoff_and_reload(self):
        orbit = Orbit(1, 8)
        self.assertEqual(orbit.markers, (27, 29, 34, 36, 37, 39, 41, 43, 48))
        lengths = set()
        for phase in (0, 1, 2):
            previous = None
            for s in orbit.calendar(phase):
                rows = [orbit.visit(s, k, phase) for k in range(8)]
                self.assertEqual({(v.source, v.old) for v in rows}, set(product(range(2), repeat=2)))
                lengths.add(s.duration)
                if previous:
                    self.assertEqual([v.answer for v in previous[::2]], [v.source for v in rows[:4]])
                for a, b in zip(rows, rows[1:]):
                    self.assertEqual(a.answer, b.old)
                    self.assertNotEqual(a.action, b.action)
                    self.assertNotEqual(a.control, b.control)
                previous = rows
        self.assertEqual(lengths, {1, 2, 3})

    def test_arbitrary_suffix(self):
        orbit = Orbit(7, 4)
        for s in orbit.calendar(1):
            w = orbit.at(period(0)+s.load)
            for value in range(8):
                x = (w & ((1 << s.target)-1)) | (value << s.target)
                for k in range(3):
                    end = direct(x, s.target+3, s.duration)
                    y = direct(x, s.target+3, s.p)
                    self.assertEqual(bit(end, s.target), bit(y, s.target))
                    self.assertEqual(bit(x ^ y, s.target), orbit.visit(s, k, 1).action)
                    x = y

    def test_mixed_words(self):
        orbit = Orbit(0x203, 5)
        for kinds in ("aaaaa", "csacs", "ssccc"):
            seen = {}
            for phase in range(32):
                word = orbit.observe(phase, kinds)
                self.assertNotIn(word, seen)
                seen[word] = phase
                self.assertEqual(orbit.observe(phase+32, kinds), word)
            for k in (0, 1, 7, 21, 31):
                self.assertEqual(orbit.encode(bits(k, 5), kinds), seen[bits(k, 5)])

    def test_full_patch(self):
        orbit = Orbit(1, 4)
        phase = orbit.encode((0, 1, 1, 0))
        self.assertEqual(phase, 2)
        patch = orbit.initial(phase)
        self.assertEqual(patch.bit_length(), 4097)
        shifted = Orbit(patch, 4)
        self.assertEqual(shifted.markers, orbit.markers)
        self.assertEqual(shifted.calendar(), orbit.calendar(phase))
        self.assertEqual(shifted.observe(), (0, 1, 1, 0))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the physical comparison")
    def test_native(self):
        orbit = Orbit(7, 3)
        orbit.native(1, 4)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            Orbit(0)
        with self.assertRaises(ValueError):
            Orbit(1, 0)
        orbit = Orbit(1, 2)
        with self.assertRaises(ValueError):
            orbit.observe(-1)
        with self.assertRaises(ValueError):
            orbit.encode((0, 2))
        with self.assertRaises(ValueError):
            orbit.observe(0, "ax")
        with self.assertRaises(ValueError):
            orbit.observe(0, "s")


if __name__ == "__main__":
    unittest.main()
