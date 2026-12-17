from itertools import product
import unittest

from research.track.stripe import track_stripe as stripe


class StripeTests(unittest.TestCase):
    def test_unique_marker(self):
        with self.assertRaises(ValueError):
            stripe.install("")
        for n in range(1, 5):
            for bits in product("01", repeat=n):
                tape = "".join(bits)
                r = stripe.install(tape)
                self.assertEqual(stripe.locate(r), -stripe.body(tape))
                self.assertEqual(r.start+len(r.data)-1, 0)

    def test_stationary_and_moving(self):
        for n in range(1, 4):
            for bits in product("01", repeat=n):
                row = stripe.install("".join(bits))
                x = stripe.locate(row)
                g = -x+2
                windows = []
                for t in range(g+5):
                    windows.extend(((t, -1, 5), (t, x+t-2, 3)))
                _, samples = stripe.sample(row, windows, "python")
                lab = samples[::2]
                self.assertTrue(all(s[1] == "1" for s in lab[:g]))
                b = int(bits[0])
                self.assertEqual(lab[g][:2], str(1-b)+"0")
                self.assertEqual(int(lab[g+1][1]), 1-b)
                self.assertEqual(int(lab[g+2][2]), b)
                self.assertEqual(int(lab[g+4][4]), 1-b)
                self.assertEqual(samples[1::2],
                                 ["110" if t % 2 else "001" for t in range(g+5)])

    def test_start(self):
        for word in ("0", "1", "00", "01", "10", "11"):
            a = 1+stripe.body(word)
            tx = stripe.replay(word, ("",), 2*a-1, "python")
            self.assertEqual(tx.trigger, a+1)
            self.assertIsNone(tx.opening)
            tx = stripe.replay(word, ("",), 2*a, "python", width=2)
            self.assertEqual(tx.opening, 2*a)
            self.assertEqual(tx.heads, [])

    def test_literal(self):
        for word in ("0", "1", "00", "01", "10", "11"):
            for rules in product(("", "0", "1"), repeat=2):
                a = stripe.replay(word, rules, 410, "python", width=3)
                b = stripe.replay(word, rules, 410, "python", literal=True)
                self.assertEqual(a, b)
                self.assertEqual(a.impacts[0], (a.trigger, -1, a.trigger+2, 1, int(word[0])))
                self.assertEqual(a.impacts[1], (a.trigger+2, 1, a.trigger+4, 3, 1-int(word[0])))

    @unittest.skipUnless(stripe.EXE.is_file(), "make orbit_fast")
    def test_generated(self):
        for word in ("01", "11"):
            a = stripe.replay(word, ("0", "10"), 66000)
            b = stripe.replay(word, ("0", "10"), 66000, "scalar")
            self.assertEqual(a[1:], b[1:])
            if word == "01":
                self.assertEqual(a.impacts[4], (2560, 2492, 2568, 2500, 1))
                self.assertEqual(a.impacts[5], (2688, 2620, 2696, 2628, 0))
                self.assertEqual(a.stop, 65598)
            else:
                self.assertEqual(a.impacts[4], (19840, 19770, 19848, 19778, 0))
                self.assertEqual(a.impacts[5], (19968, 19898, 19976, 19906, 1))
                self.assertIsNone(a.stop)
            for i, (_, _, b) in enumerate(a.heads):
                self.assertEqual([x.value for x in a.impacts[i*2:i*2+2]], [b, 1-b])


if __name__ == "__main__":
    unittest.main()
