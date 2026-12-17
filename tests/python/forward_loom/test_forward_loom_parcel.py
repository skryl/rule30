import unittest
from itertools import product

from research.forward_loom.parcel.forward_loom_parcel import Report, replay, script, wait_pair


class ParcelTests(unittest.TestCase):
    def test_wait(self):
        for k in (0, 1, 3, 7):
            off, on, age = wait_pair(k)
            self.assertEqual(off, Report("0000", 1, None, None, 188+108*k))
            self.assertEqual(on, Report("0001", 2, 12*k+25, 188+108*k, None))
            self.assertEqual(age, 12*k+17)

    def test_controls(self):
        for w in ("", "0", "001", "10111", "11"):
            off, on = (script(b, w) for b in (0, 1))
            self.assertEqual(len(off), 54*(len(w)+5))
            self.assertEqual([i for i, v in enumerate(on) if v != off[i]], [42])

    def test_opposite_histories(self):
        for k in range(4):
            for word in product("01", repeat=k):
                w = "".join(word)
                a, b = replay(0, w), replay(1, w)
                self.assertEqual(a.altered_alarm, b.alarm)
                self.assertEqual(b.altered_alarm, a.alarm)

    def test_additional_writes(self):
        a = replay(1, "110")
        self.assertEqual(a, Report("0001", 4, None, None, 184))
        self.assertEqual(replay(0, "110").alarm, 184)


if __name__ == "__main__":
    unittest.main()
