from itertools import combinations
import unittest

from research.compass_bell_seven_sound.transfer.compass_bell_aperture_seven_sound_transfer import companions, project, raw, toy


class Transfer(unittest.TestCase):
    def test_projection(self):
        for m in (1, 2, 3):
            ages = set()
            for indices in combinations(range(2*m), m):
                word = "".join(str(int(i in indices)) for i in range(2*m))
                r = companions(word[:m], word[m:])
                self.assertEqual(len(r.negative), m+1)
                self.assertNotIn(r.age, ages)
                ages.add(r.age)

    def test_large(self):
        a = "01100101"
        r = companions(a, a)
        self.assertEqual(r.index, 14*(8*8+2)+56*7+14*3+42+17)
        v = raw(a, a, 2, False)
        self.assertEqual(project(v), raw(a, a, 0, True))

    def test_bad(self):
        for a, b, p in (("", "", 0), ("0", "0", 1), ("1", "0", 2),
                        ("x", "1", 0), ("00", "1", 0)):
            with self.assertRaises(ValueError):
                raw(a, b, p, False)

    def test_tap(self):
        for k in (4, 9, 11):
            r = toy(k)
            self.assertEqual(set(r.values()), set(range(1 << (k-3))))
