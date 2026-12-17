import unittest
from itertools import product
from random import Random

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import install, replay as plain
from research.double_relay_bobbin_track.heddle_ripple.double_relay_bobbin_track_heddle_ripple import (
    CONTACTS, GUARD, adjacent, check_priority, confirm, prefixes, replay,
)
from research.flare.first.flare_first import packed


class RippleTests(unittest.TestCase):
    def test_prefix_table(self):
        self.assertEqual(prefixes(), {(0, 0): 5, (0, 1): 6, (1, 0): 2, (1, 1): 1})

    def test_nand(self):
        for a, b in product((0, 1), repeat=2):
            x = adjacent(a, b, "0100", "011")
            base = adjacent(0, 0, "0100", "011")
            self.assertEqual([x[j] for j in (17, 18)], [a, b])
            self.assertTrue(all(x[j] == base[j] for j in range(-10, 75) if j not in (17, 18)))
            tr = replay(x, 360)
            self.assertEqual(tr.read(0), f"{a}{1-b}")
            confirm(tr, None if a and b else 0)
            self.assertEqual(tr.column, plain(x, 360).column)

    def test_both_independent_edits(self):
        rand = Random(773)
        for _ in range(10):
            x = install(packed(GUARD >> 2, 15) + packed(rand.getrandbits(42), 42), "01")
            natural = replay(x, 150)
            confirm(natural, natural.first())
            for a, b in product((0, 1), repeat=2):
                tr = replay(x, 150, {2: a, 8: b})
                self.assertEqual(tr.read(0), f"{a}{b}")
                if a and not b:
                    self.assertEqual(tr.windows[1], GUARD)
                else:
                    confirm(tr, 0)

    def test_late_veto(self):
        for i, n in enumerate(CONTACTS):
            tr = replay(adjacent(1, 1), 2700, {11*n + 8: 1})
            self.assertEqual(tr.read(n), "11")
            confirm(tr, n)

    def test_all_priority_inputs(self):
        for bits in product("01", repeat=4):
            v = "".join(bits)
            tr, retry = check_priority(v, "0110", "110")
            if v == "1111":
                self.assertIsNone(retry)
                self.assertFalse(tr.reports)
                continue
            i = v.index("0")
            self.assertEqual(tr.first(), CONTACTS[i])
            self.assertEqual(retry.reports[0], tr.reports[0]+11)
            self.assertEqual(retry.read(CONTACTS[i]+1), ("00", "00", "11", "11")[i])
            self.assertEqual(retry.column[:11*CONTACTS[i]+14], tr.column[:11*CONTACTS[i]+14])

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            adjacent(1, 2)
        with self.assertRaises(ValueError):
            replay(install(), 9, {10: 0})
        with self.assertRaises(ValueError):
            replay(install(), 7).read(0)
        with self.assertRaises(ValueError):
            check_priority("1001", ticks=40)


if __name__ == "__main__":
    unittest.main()
