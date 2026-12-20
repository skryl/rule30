"""Whole ordinary panels, physical wiring and independent tag commands."""
import unittest
from itertools import product

from research.track.spool.switch import capacity, layout, panels, replay


class Switch(unittest.TestCase):
    def test_literal(self):
        for w in ["0010101", "01101"]:
            h, t, bits, _ = layout(w)
            r = 3*capacity("10")+1
            rows = panels(bits, r)
            self.assertEqual(rows, panels(bits, r, True))
            self.assertEqual([row.literal() for row in rows],
                             [(1-int(b), int(b)) for b in bits])
            self.assertEqual(list(replay("10", w, literal=True)), list(replay("10", w)))

    def test_all_small(self):
        for size in range(9):
            for word in product("01", repeat=size):
                w = "".join(word)
                h, _, _, _ = layout(w)
                for p in ("00", "01", "10", "11", "1001", "101100", "01001001"):
                    readings = list(replay(p, w))
                    self.assertEqual(len(readings), 2*h+8)

    def test_one_site_per_literal(self):
        for n in range(1, 48):
            w = "0"*n
            _, _, baseline, positions = layout(w)
            self.assertEqual(len(set(positions)), n)
            for i in range(n):
                _, _, shifted, _ = layout(w[:i]+"1"+w[i+1:])
                self.assertEqual([j for j, (a,b) in enumerate(zip(baseline, shifted)) if a != b],
                                 [positions[i]])

    def test_remote_phase(self):
        # Selected sites 2, 6, 10. Change site 2 only.
        for n in (11, 15, 31, 63):
            a, b = "1"*n, "110"+"1"*(n-3)
            x = list(replay("110010", a))
            y = list(replay("110010", b))
            self.assertNotEqual(x[-2][3][1], y[-2][3][1])
            self.assertNotEqual(x[-2][3][0], y[-2][3][0])

    def test_bad_payload(self):
        for p in ("", "101", "2x"):
            with self.assertRaises(ValueError):
                list(replay(p, "0"))


if __name__ == "__main__":
    unittest.main()
