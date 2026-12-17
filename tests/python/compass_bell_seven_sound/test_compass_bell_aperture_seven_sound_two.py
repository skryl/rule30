import unittest
from itertools import product

from research.compass_bell_seven_sound.two import compass_bell_aperture_seven_sound_two as two


class TwoTests(unittest.TestCase):
    def test_guard(self):
        for m, bit, gap in product((0, 1, 4), (0, 1), (-1, 0, 1)):
            guard = max(0, m+gap)
            report = two.replay(m, bit, guard)
            if bit and m <= guard:
                self.assertEqual(report.two, 1241+1677*m)
                self.assertEqual(report.two, report.pair)
            else:
                self.assertTrue(all(v is None for v in report))

    def test_contacts(self):
        for t, j, bit in product((0, 1, 9, 13), (0, 1), (0, 1)):
            for word in (0, 0xABCDEF, (1 << 912)-1):
                report = two.from_contact(t, j, bit, word)
                if bit:
                    self.assertEqual(report.echo, 130*t+974+1677*j)
                    self.assertEqual(report.inlet, 130*t+1058+1677*j)
                else:
                    self.assertTrue(all(v is None for v in report))

    def test_first_three_phases(self):
        self.assertEqual([two.listen(w, 42) for w in (4, 3, 0)], [3, 5, 9])
        self.assertEqual(two.listen(9, 42), 35)
        self.assertIsNone(two.listen(34, 42))

    def test_exclude_phase_eleven(self):
        for z in range(512):
            row = 0xBD | (z << 9)
            seen = []
            for t in range(3, 12):
                if t in two.ACTIVE:
                    seen.append((row >> 9) & 1)
                row = two.step(row)
            self.assertNotEqual(seen, [0, 0, 0, 1])

    def test_cone(self):
        self.assertEqual(two.cone(), 64)

    def test_validation(self):
        with self.assertRaises(ValueError):
            two.trace(0, 33, 0, 2)
        with self.assertRaises(ValueError):
            two.from_contact(0, 0, 2, 0)
        with self.assertRaises(ValueError):
            two.listen(-1, 1)


if __name__ == "__main__":
    unittest.main()
