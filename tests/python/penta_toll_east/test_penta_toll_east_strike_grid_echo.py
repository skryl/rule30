"""Check the one-cell path, the first return and exact small edge recurrences."""

from itertools import product
import unittest

from research.penta_toll_east.strike_grid_echo.penta_toll_east_strike_grid_echo import (
    GROUP, PHASE, center, check, check_echo, goal, next_date, observes, prompt, site, tick,
)
from research.general.recurrent.recurrent import _evolve


class StrikeGridEcho(unittest.TestCase):
    def test_paths(self):
        self.assertEqual(GROUP, 3670016)
        self.assertEqual(PHASE, 3215284)
        self.assertEqual(site(0), 9)
        self.assertEqual(site(PHASE), -8)
        self.assertEqual(site(PHASE-1), PHASE+8)
        self.assertEqual(site(PHASE+1), PHASE+10)
        self.assertEqual(site((1 << (PHASE+16))+PHASE), (1 << (PHASE+16))+PHASE+9)
        check_echo(PHASE, PHASE+17)
        check_echo(PHASE, PHASE+18)
        with self.assertRaises(ValueError):
            check_echo(PHASE, PHASE+16)
        with self.assertRaises(ValueError):
            site(-1)

    def test_decisions(self):
        self.assertFalse(check("00011"))
        self.assertEqual(check("00110"), (tick(29),))
        self.assertEqual(check("0", "growth"), (PHASE,))
        self.assertFalse(check("1", "growth"))
        self.assertEqual(check(""), (PHASE,))
        for size in range(7):
            for w in map("".join, product("01", repeat=size)):
                for family in ("order", "growth"):
                    direct = check(w, family)
                    self.assertLessEqual(len(direct), 1)
                    if direct:
                        self.assertEqual(direct[0] % GROUP, PHASE)

    def test_zigzag(self):
        for tick0 in (0, PHASE, GROUP, 3*GROUP+PHASE):
            for t in range(max(0, tick0-12), tick0+13):
                self.assertEqual(prompt(t), prompt(t+GROUP))
                self.assertLessEqual(abs(prompt(t+1)-prompt(t)), 1)
                self.assertEqual(prompt(t+1) == prompt(t),
                                 t % GROUP in (PHASE-1, PHASE))

    def test_bounded_speed(self):
        d, p = next_date(PHASE)
        lead = 1 << d
        self.assertEqual(d, 4194304)
        self.assertEqual(goal(d), p)
        self.assertEqual(center(lead+p), lead-8)
        for age in (0, p//2, p, 2*p+2):
            for t in range(lead+age-2, lead+age+3):
                v = center(t+1)-center(t)
                self.assertIn(v, (-1, 0, 1, 2))
                self.assertEqual(v == 0, t == lead+p)
        for k in (1, 3, 7, 20, 12345):
            sample = PHASE+GROUP*k
            exponent, _ = next_date(sample)
            self.assertEqual(goal(exponent), sample)
            self.assertGreater(exponent, sample+17)

    def test_every_local_neighborhood(self):
        for cells in map("".join, product("01", repeat=8)):
            data = tuple(map(int, cells))
            after = "".join(str(a ^ (b | c)) for a, b, c in zip(data, data[1:], data[2:]))
            before = cells[1:-1]
            for speed in (-1, 0, 1, 2):
                self.assertEqual(observes(before, after, speed),
                                 speed == 0 and before.startswith("0111"))
                if speed <= 1:
                    self.assertEqual(observes(before, after, speed, True),
                                     speed == 0 and before.startswith("011"))

    def test_actual_launch(self):
        # Two packed Rule 30 slices. The second has origin -19.
        for label, packet in enumerate((78, 238, 26, 50, 178)):
            mid = _evolve((packet << 19) | 27566, 13)
            row = _evolve((mid << 19) | 286418, 6)
            self.assertEqual((row >> 11) & 1, int(label == 1))
            if label == 1:
                self.assertEqual((row >> 10) & 15, 0b1110)

    def test_finite_rays(self):
        # Rank zero is the moving edge, ranks behind it grow to the left.
        for d in range(1, 9):
            mask = (1 << d)-1
            for bits in range(1 << d):
                row = bits
                for _ in range(1 << d):
                    row = (row ^ ((row << 1) | (row << 2))) & mask
                self.assertEqual(row, bits)


if __name__ == "__main__":
    unittest.main()
