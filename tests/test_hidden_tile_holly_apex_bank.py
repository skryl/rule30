import os
import unittest

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_bank.hidden_tile_holly_apex_bank import next_value, physical, replay


class BankTests(unittest.TestCase):
    def test_five_pops(self):
        x, y = "01000", "00100"

        def records(v):
            return "".join((x, y)[int(c)] for c in word(v, 4))

        for v in range(16):
            w = records(v)
            for rule in ("10000", y, x, "0", "00110"):
                w = w[1:] + (rule if w[0] == "1" else "")
            self.assertEqual(w, records(physical(v, "shift")))

    def test_table(self):
        for control in ("shift", "gate"):
            table = [physical(v, control) for v in range(16)]
            self.assertEqual(sorted(table), list(range(16)))
            self.assertEqual(table, [next_value(v, control) for v in range(16)])
        changed = [v for v in range(16)
                   if next_value(v, "shift") != next_value(v, "edited")]
        self.assertEqual(changed, [12])

    def test_tour(self):
        v, seen = 0, []
        while v not in seen:
            seen.append(v)
            v = physical(v, "gate")
        self.assertEqual(v, 0)
        self.assertEqual(sorted(seen), list(range(15)))
        self.assertEqual(physical(15, "gate"), 15)

    def test_composition(self):
        for p in range(2):
            for q in range(2):
                v = 4*p+8*q
                r = 1-(p & q)
                s = 1-(q & r)
                first = physical(v, "gate")
                self.assertEqual(first, 2*p+4*q+8*r)
                self.assertEqual(first, next_value(v, "edited"))
                self.assertEqual(physical(first, "gate"), p+2*q+4*r+8*s)

    @unittest.skipUnless(os.getenv("APEX_BANK_FULL"), "long exact light cones")
    def test_all_orbits(self):
        for control in ("shift", "gate", "edited"):
            for v in range(16):
                _, path = replay(v, control, 4)
                self.assertEqual(path[0], v)
                if control != "gate":
                    self.assertEqual(path[-1] & 1, path[1] >> 3)


if __name__ == "__main__":
    unittest.main()
