import unittest

from research.double_relay_bobbin_track.three.double_relay_bobbin_track_three import replay
from research.flare.track_nine.flare_track_nine import PAYLOAD, install, run, source


class Nine(unittest.TestCase):
    def test_date(self):
        for b in "01":
            for k in "01":
                with self.subTest(b=b, k=k):
                    r = run(b, k)
                    self.assertEqual((r.width, r.through), (33, 14603))
                    observed = (r.triple, r.empty, r.first_00_end)
                    if b == "1":
                        self.assertEqual(observed, (None, None, None))
                    elif k == "0":
                        self.assertEqual(observed, (49, 4456, 14317))
                    else:
                        self.assertEqual(observed, (50, 4520, 14603))
        self.assertEqual(run("0", "0", backend="python").first_00_end, 14317)

    def test_literal(self):
        def changes(a, c):
            self.assertEqual((a.start, a.left, a.right, len(a.data)),
                             (c.start, c.left, c.right, len(c.data)))
            return [a.start+i for i, (u, v) in enumerate(zip(a.data, c.data)) if u != v]
        a = install("0", "0")
        self.assertEqual(changes(a, install("1", "0")), [271])
        self.assertEqual(changes(a, install("0", "1")), [153+143*49])
        self.assertEqual(changes(a, install("1", "1")), [271, 153+143*49])

    def test_larger_source(self):
        for k in (0, 56, 113):
            e = "1"*k+"0"*(113-k)
            w = source("0", e, 455)
            self.assertEqual(w[2], "0")
            self.assertEqual(w[4:4+4*113:4], e)
            self.assertEqual(len(w), 1825)
            h = 40*1825+64*(3073+k)
            t = replay(PAYLOAD, w, h+1)
            self.assertEqual(t.empty, h)
            self.assertEqual(tuple(j for j in t.fired if (j+10-40*1825) % 64 == 0), (h-10,))

    def test_bad(self):
        for args in (("0", "01", 455), ("0", "11", 7), ("1", "", 8), ("0", "a", 7)):
            with self.assertRaises(ValueError):
                source(*args)
            with self.assertRaises(ValueError):
                install(*args)
