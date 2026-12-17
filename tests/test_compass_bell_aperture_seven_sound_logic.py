import unittest
from itertools import product

from research.compass_bell_seven_sound.logic.compass_bell_aperture_seven_sound_logic import contacts, gap, monitor, payload


class LogicTests(unittest.TestCase):
    def test_three_switches(self):
        x = payload("000")
        for i, r in enumerate((43, 40, 38)):
            w = "0"*i + "1" + "0"*(2-i)
            self.assertEqual(payload(w) ^ x, 1 << (r-1))
        with self.assertRaises(ValueError):
            payload("10")

    def test_all(self):
        expected = {
            "000": (20, 8, 285), "010": (52, 8, 701),
            "011": (62, 8, 831), "100": (16, 17, 233),
        }
        for triple in product("01", repeat=3):
            w = "".join(triple)
            trace = monitor(payload(w))
            if w in expected:
                self.assertEqual(trace[:3], expected[w])
                self.assertIsNone(trace.lock)
            else:
                self.assertIsNone(trace.first_break)
                self.assertLessEqual(trace.lock, 559)

    def test_every_noninitial_launch(self):
        count = 0
        for bits in ("000", "010", "011", "100"):
            path = contacts(bits)
            self.assertFalse(path[-1].tape)
            for e in path:
                self.assertEqual(e.bit, int((e.tape or bits)[0]))
                rank, age, high, point, low = gap(bits, e)
                self.assertTrue(low < point < high)
                if e.index:
                    count += 1
                    copy = monitor(payload(bits), (e.tick, e.site))
                    self.assertIsNone(copy.first_break)
                    self.assertLessEqual(copy.lock, 962)
        self.assertEqual(count, 11)

    def test_generated(self):
        self.assertEqual(contacts("011"), (
            (0, "11", 0, 40, 1), (1, "10", 18, 56, 1),
            (2, "01", 86, 123, 0), (3, "1", 110, 145, 1), (4, "", 126, 158, 0)))
        self.assertEqual(gap("011", contacts("011")[-1]), (9, 1055, 25, 24, 23))

    def test_reverse(self):
        self.assertEqual(contacts("111")[1], (1, "11", 34, 73, 0))
        self.assertEqual(monitor(payload("111"), (34, 73)).first_break, 623)


if __name__ == "__main__":
    unittest.main()
