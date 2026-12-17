import unittest

from research.quick_stop.loopback.quick_stop_loopback import WORDS, encode, replay


class LoopbackTests(unittest.TestCase):
    def test_every_input(self):
        for w, result in zip(WORDS, (21, 32, 32, 43, None, 43, None), strict=True):
            with self.subTest(word=w):
                self.assertEqual(replay(w, 2, "python").signal, result)
                self.assertEqual(replay(w, 12).signal, result)
                self.assertEqual(len(encode(w).data), 40)

    def test_sites(self):
        def changed(a, b):
            return {i-4 for i, (u, v) in enumerate(zip(encode(a).data, encode(b).data,
                                                       strict=True)) if u != v}
        for digit in ("0", "1"):
            self.assertEqual(changed("0"+digit, "1"+digit), {22, 24, 26, 30, 31})
            self.assertEqual(changed(digit+"0", digit+"1"), {23, 28})
        self.assertEqual(changed("0", "1"), {22})

    def test_reread(self):
        for w in ("01", "11"):
            r = replay(w, 12)
            self.assertEqual(r.states[1:25], ("1", "11")*12)
            self.assertEqual(r.writes[:12], tuple(range(11, 264, 22)))
            for j in (0, 1, 12):
                for site in (22, 23, 24):
                    r = replay(w, diagnostic=(j, site))
                    self.assertEqual(r.signal, 22*j+(65 if site == 23 else 43))
                    self.assertEqual(r.states[-2], "1" if site == 24 else "0")

    def test_domain(self):
        for w in ("01X", "000", "A"):
            with self.assertRaises(ValueError):
                encode(w)
        with self.assertRaises(ValueError):
            replay("10", diagnostic=(1, 23))
