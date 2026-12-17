import unittest
from itertools import product

from research.watch_head_canal.cascade.watch_head_canal_cascade import DELAYED, PAIRS, packed, replay


class CanalCascadeTests(unittest.TestCase):
    def test_layout(self):
        z = packed("11", "11")
        self.assertEqual(z, 0xF499564A5C1180B6)
        self.assertEqual(z ^ packed("11", "01"), 1 << 16)
        self.assertEqual(z ^ packed("11", "10"), 1 << 18)
        self.assertEqual(z ^ packed("01", "11"), 1 << 11)
        self.assertEqual(z ^ packed("10", "11"), 1 << 7)

    def test_table(self):
        for p, q in product(PAIRS, repeat=2):
            a = replay(p, q, right="10011")
            self.assertEqual(a.flips, ())
            self.assertEqual(a.contact, int(p == q == "11"))
            self.assertEqual(a.tapes[-1] == "", p[1] == "1")
            if p[1] == "0":
                self.assertIsNone(a.alarm)
            elif p == "01":
                self.assertEqual(a.alarm, 1698)
            else:
                self.assertEqual(a.alarm, 2764 if q == "11" else 1711)

    def test_repeated(self):
        for n in (0, 1, 3):
            a = replay(n=n, right="10111")
            self.assertEqual(a.stations, DELAYED)
            self.assertEqual([t for t, z in a.stations if z == 0x5EDB], [298, 700, 946])
            self.assertEqual(a.alarm, 2764+1677*n)
            self.assertEqual(a.fire, a.alarm-8)

    def test_bypass(self):
        for p, q in product(PAIRS, repeat=2):
            a = replay(p, q)
            b = replay(p, q, clear=True)
            self.assertEqual(a.tapes, b.tapes)
            if p == q == "11":
                self.assertEqual(b.flips, ((48, 532),))
                self.assertEqual(a.alarm-b.alarm, 13*81)
                self.assertEqual(b.stations, replay("11", "00").stations)
            else:
                self.assertEqual(a, b)

    def test_python(self):
        for clear in (True, False):
            a = replay(clear=clear, right="101")
            b = replay(clear=clear, right="101", backend="python")
            self.assertEqual(a.stations, b.stations)
            self.assertEqual(a.alarm, b.alarm)
            self.assertEqual(a.flips, b.flips)


if __name__ == "__main__":
    unittest.main()
