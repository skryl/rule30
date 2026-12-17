from itertools import product
import unittest

from research.track.native import track_native as native
from research.track.seed import track_seed as seed


class NativeTests(unittest.TestCase):
    def test_pipeline(self):
        for n in range(1, 48):
            tx = native.Divider(n)
            for t in range(1, 2100):
                j = (t & -t).bit_length()-1
                self.assertIs(tx.tick(), None if j >= 3*n else j % 3 == 0)

    def test_first_admission(self):
        for n in range(1, 4):
            for bits in product("01", repeat=n):
                word = "".join(bits)
                a = 8**n
                tx = native.Sender(n)
                row = seed.install(word)
                windows = [(t, t-n-2-63, 64) for t in range(a+min(a, 60))]
                _, raw = native.sample(row, windows, "python")
                for t, sample in enumerate(raw):
                    tx.tick(t, sample[::-1])
                self.assertEqual(list(tx.breaks), [a])
                g, x, d = tx.breaks[a]
                self.assertEqual(g, a+(d+1)//2)
                self.assertEqual(x, a-n-2-d+(d+1)//2)
                self.assertEqual(raw[g][63-d], "0")

    def test_same_receiver(self):
        for word in ("0", "1", "00", "01", "10", "11"):
            for rules in product(("", "0", "1"), repeat=2):
                a = native.replay(word, rules, 410, "python", width=3)
                b = native.replay(word, rules, 410, "python", literal=True)
                c = seed.replay(word, rules, 410, "python")
                self.assertEqual(a, b)
                self.assertEqual(a[:-1], c)

    def test_unary_endpoint(self):
        # D3 = 2K for this tape. No travel precedes the first low.
        tx = native.Sender(1)
        row = seed.install("1")
        _, raw = native.sample(row, [(t, t-3-31, 32) for t in range(9)], "python")
        for t, sample in enumerate(raw):
            tx.tick(t, sample[::-1])
        self.assertEqual(tx.breaks[8], (8, 5, 0))

    @unittest.skipUnless(native.EXE.is_file(), "make orbit_fast")
    def test_contacts(self):
        for word in ("01", "11"):
            a = native.replay(word, ("0", "10"), 66000)
            b = native.replay(word, ("0", "10"), 66000, "scalar")
            self.assertEqual(a[1:], b[1:])
            if word == "01":
                self.assertEqual(a.impacts[0], (2560, 2546, 2565, 2551, 1))
                self.assertEqual(a.impacts[1], (2688, 2674, 2693, 2679, 0))
                self.assertEqual(a.stop, 65554)
            else:
                self.assertEqual(a.impacts[0], (19840, 19830, 19843, 19833, 0))
                self.assertEqual(a.impacts[1], (19968, 19958, 19971, 19961, 1))
                self.assertIsNone(a.stop)
            for i, (_, _, b) in enumerate(a.heads[2:]):
                self.assertEqual([x.value for x in a.impacts[i*2:i*2+2]], [b, 1-b])


if __name__ == "__main__":
    unittest.main()
