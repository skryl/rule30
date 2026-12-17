import unittest
from itertools import combinations, product
from pathlib import Path

from research.coupler.lead.coupler_lead import LATE, SINGLES, armed, masks, next_low, panel, replay, sheets
from research.coupler.wicket.coupler_wicket import mounted
from research.general.orbits.orbits import sample


class LeadTests(unittest.TestCase):
    def test_sheets(self):
        source = Path(__file__).resolve().parents[3]/"Rule30"/"CouplerLead.lean"
        table = [int(line.split("=>")[1], 16) for line in source.read_text().splitlines()
                 if line.startswith("  | ") and "=> 0x" in line]
        self.assertEqual(table, list(sheets()))
        self.assertEqual(table[0].bit_count(), 10)
        self.assertEqual(table[0] & table[-1], sum(1 << w for w in LATE))

    def test_masks(self):
        accepted = masks()
        self.assertEqual(len(accepted), 157)
        self.assertEqual(tuple(j for j in range(11) if 1 << j in accepted), SINGLES)

        def independent(pins):
            return all(sum(1 << p for p, flag in zip(pins, choice) if flag) in accepted
                       for choice in product((0, 1), repeat=len(pins)) if any(choice))

        for size, count in enumerate((6, 13, 10, 0), start=1):
            self.assertEqual(sum(independent(w) for w in combinations(SINGLES, size)), count)

    def test_five_inputs(self):
        for u, v, r, s, t in product((0, 1), repeat=5):
            x = 30+64+32*u+128*v+256*r+512*s+1024*t
            expected = bool(u and v and r != s and not (r and t))
            self.assertTrue(armed(x))
            self.assertEqual(next_low(x), expected)
            self.assertEqual(x in LATE, expected)

    def test_panel(self):
        for u, v in product((0, 1), repeat=2):
            x = panel(u, v, "11010")
            a = x.start
            _, rows = sample(x, [(t, 0, a+11) for t in range(68)])
            self.assertEqual((x[a+5], x[a+15]), (u, v))
            self.assertEqual(rows[11][a+8:], f"{1-u}{u}{u^v}")
            if u or not v:
                self.assertEqual(replay(x, 2)[2], 57)
            else:
                self.assertNotIn("010", "".join(r[0] for r in rows))
                self.assertEqual(rows[22][a+3], "1")

    def test_late(self):
        for seed, k, code in ((2377, 101, 0x1fe), (4885, 176, 0x2fe), (4375, 191, 0x6fe)):
            x = mounted(f"{seed:b}"[::-1])
            self.assertEqual(replay(x, k)[1:], (code, 11*k+35))
