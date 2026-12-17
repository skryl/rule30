import unittest

from research.compass_queue.flare_drift_grid_resume.compass_queue_flare_drift_grid_resume import change, date, generated
from research.general.orbits.orbits import EXE


class ResumeTest(unittest.TestCase):
    def test_errors(self):
        for args in ((1, 2, "11", 0), (3, 0, "00", 0), (1, 1, "10", -1)):
            with self.assertRaises(ValueError):
                generated(*args)
        with self.assertRaises(ValueError):
            change("10", 2, -1)

    def test_last(self):
        self.assertEqual(change("10", 3, 0, "python").first, date(3)+11)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_insert(self):
        for m in range(3):
            for i in range(m+1):
                for mark, g in (("11", "001"), ("10", "0")):
                    j = 3*m+1
                    v = generated(m, i, mark, j)
                    self.assertIsNone(v.original)
                    self.assertEqual(v.raw, "11010")
                    self.assertEqual(v.commands[0], (date(j), 0, "01"*i+g+"01"*(m-i)))
                    self.assertEqual(v.commands[2*i], (date(j+2*i), 0, g+"01"*m))
                    self.assertEqual(v.commands[-1][0], v.first)
                    self.assertEqual(v.commands[-1][2], "")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_advance(self):
        for j in (0, 1, 3, 5):
            for q in range(6-j):
                v = change("11", j, q)
                self.assertEqual((v.first, v.original), (date(j+q), date(6)))
                self.assertEqual(v.commands[-1][2], "")
        with self.assertRaises(ValueError):
            change("11", 4, 3)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_late(self):
        for w, n in (("10", 3), ("11", 6), ("011001", 15), ("011101", 18)):
            for j in (0, 1, n//2, n-1, n):
                v = change(w, j, n-j)
                self.assertEqual(v.raw[0], "0")
                self.assertEqual((v.original, v.first), (date(n), date(n)+11))


if __name__ == "__main__":
    unittest.main()
