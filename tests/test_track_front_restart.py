import unittest
from pathlib import Path

from research.coupler.wicket.coupler_wicket import mounted, sample
from research.track.front_restart.track_front_restart import bit, certificate, packed


class Restart(unittest.TestCase):
    def test_all_leaves(self):
        table = certificate()
        self.assertEqual((len(table), table[0] % 256), (401, 30))
        lean = Path(__file__).resolve().parents[1]/"Rule30"/"TrackFrontRestart.lean"
        self.assertIn(hex(packed(table)), lean.read_text())

        def ceiling(w):
            j = 0
            for x in w[6:]:
                if table[j] < 256:
                    break
                j = (table[j] >> 8)+x
            return table[j] % 256

        def descend(j, s):
            a, r = divmod(table[j], 256)
            if a:
                self.assertEqual(r, max(descend(a, s+(0,)), descend(a+1, s+(1,))))
            else:
                self.assertTrue(0 < r <= 30)
                states = {s}
                for t in range(11):
                    extended = ((int(bit(1+39*t)),)+x+(b,)
                                for x in states for b in range(2))
                    states = {tuple(a ^ (b | c) for a, b, c in zip(x, x[1:], x[2:]))
                              for x in extended}
                for x in states:
                    if x[:6] == s[:6]:
                        self.assertLess(ceiling(x), r)
            return r

        descend(0, (0, 1, 1, 1, 1, 1))

    def test_actual_visits(self):
        x = mounted(f"{4375:b}"[::-1])
        _, rows = sample(x, [(11*k, x.start, 6) for k in range(192)])
        self.assertEqual(rows[-1], "011011")
        for j in range(191-31):
            self.assertTrue(any(s[:4] == "0101" for s in rows[j:j+32]))
