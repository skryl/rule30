import unittest

from research.general.watched import watched as w


class WatchedTest(unittest.TestCase):
    def test_actual_row(self):
        for seed in range(256):
            a = w.replay(seed, 20)
            for x in a.words:
                y, flag = w.rewrite(x)
                self.assertEqual(flag, w.marked(x))
                self.assertEqual(w.undo(y), x)

    def test_table(self):
        for j in range(16):
            for k in range(16):
                p = {w.action(i, j, k) for i in range(16)}
                self.assertEqual(p, set(range(16)))
        for x in range(4096):
            self.assertEqual(w.sweep(x), w.rewrite(x)[0])

    def test_trap(self):
        for x in w.ZONE:
            for j in range(16):
                y, hit = w.rewrite(x | (j << 12))
                self.assertFalse(hit)
                self.assertIn(y & 4095, w.ZONE)
                self.assertEqual(y & 15, 7 - (x & 15))
                edited = w.rewrite((x | (j << 12)) ^ 1)
                self.assertEqual(edited[0] & 1, 0)
                self.assertEqual(edited[1], x & 1)

    def test_gates(self):
        for g in range(16):
            for a in (0, 1):
                for b in (0, 1):
                    x = w.gate(g, a, b)
                    self.assertEqual((x >> 14) & 3, a + 2 * b)
                    for v in (0, 0xFACE, 0x5A5A):
                        r = w.replay(x | (v << 52), 30)
                        if (g >> (a + 2 * b)) & 1:
                            self.assertEqual(r.first, 52)
                        else:
                            self.assertLessEqual(r.suspended, 20)

    def test_fresh_bit(self):
        a, b = (w.replay(x, 40) for x in w.SWITCH)
        self.assertEqual(a.words[0] ^ b.words[0], 1 << 11)
        self.assertEqual(a.words[5] ^ b.words[5], 1 << 31)
        self.assertEqual(a.suspended, 72)
        self.assertEqual(b.first, 108)
        self.assertEqual(w.replay(w.SWITCH[1], 40, (20, 33)).suspended, 72)
        self.assertEqual(w.replay(w.SWITCH[0], 40, (20, 33)).first, 108)

    def test_program(self):
        a = w.replay(0x71A09)
        b = w.replay(0x71A09, flip=(28, 47))
        self.assertEqual(a.first, 240)
        self.assertEqual(b.suspended, 140)
        raw = [x % 256 for x in a.words]
        edited = [x % 256 for x in b.words]
        self.assertEqual(raw[:15], raw[15:30])
        self.assertEqual(raw[:11], raw[30:41])
        self.assertNotEqual(raw[11], raw[41])
        self.assertEqual(raw[:31], edited[:31])
        self.assertNotEqual(raw[31], edited[31])


if __name__ == "__main__":
    unittest.main()
