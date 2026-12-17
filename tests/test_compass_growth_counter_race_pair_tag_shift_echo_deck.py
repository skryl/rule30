import unittest
from itertools import product

from research.compass_growth.counter_race_pair_tag_shift_echo.compass_growth_counter_race_pair_tag_shift_echo import Layout, replay, smallest
from research.compass_growth.counter_race_pair_tag_shift_echo_deck.compass_growth_counter_race_pair_tag_shift_echo_deck import (
    assign, contacts, intervention, pending, sheet, slots, swap, tick, vector,
)
from research.general.orbits.orbits import sample


class TestEchoDeck(unittest.TestCase):
    def test_all_vectors(self):
        for length in range(1, 6):
            n = smallest(length)
            words = tuple(map("".join, product("01", repeat=length)))
            logs = {v: vector(Layout(n, v), False) for v in words}
            self.assertEqual(set(logs.values()), set(words))
            for v, data in logs.items():
                layout = Layout(n, v)
                self.assertEqual(vector(layout, True), data)
                self.assertEqual(assign(n, data), v)
                for marked in (False, True):
                    q = pending(layout, marked)
                    self.assertEqual("".join(q[k] for k in slots(layout, marked)), v)

    def test_live_sites(self):
        from research.compass_growth.counter_race_pair_tag_shift_echo.compass_growth_counter_race_pair_tag_shift_echo import encode

        for marked in (False, True):
            layout = Layout(1, "11000")
            sites = contacts(layout)
            self.assertEqual(sites, (1723, 1701, 1679, 1657, 1635))
            self.assertEqual(tick(layout), 321)
            self.assertEqual(len(sheet(layout, marked)), 91)
            _, raw = sample(encode(layout, marked), [(321, x, 1) for x in sites], "python")
            self.assertEqual("".join(raw), "10101")
            for j in range(5):
                edit, observed, old, new = intervention(layout, marked, j)
                self.assertEqual(edit, (321, sites[j]))
                self.assertEqual(observed, 441+22*j)
                self.assertNotEqual(old, new)

    def test_all_two_bit_rewrites(self):
        for old, new in product(("00", "01", "10", "11"), repeat=2):
            for marked in (False, True):
                layout = Layout(0, old)
                out = swap(0, old, new, marked)
                self.assertEqual(out.tick, tick(layout))
                self.assertTrue(all(layout.ports[2]+10 < x < layout.ports[3]
                                    for x in out.changed_sites))
                self.assertEqual(len(out.changed_slots), sum(x != y for x, y in zip(old, new)))
                self.assertEqual(bool(out.changed_sites), old != new)
                self.assertEqual(out.alarms, replay(0, old, marked).alarms)

    def test_different_sides(self):
        for marked in (False, True):
            z = swap(1, "11000", "00110", marked, laps=70)
            self.assertEqual(z.changed_slots, tuple(i+int(marked) for i in (64, 76, 88, 100)))
            self.assertEqual(z, swap(1, "11000", "00110", marked, laps=70, backend="python"))
            self.assertEqual(z.alarms, (None, None) if marked else (756, 759))
        with self.assertRaises(ValueError):
            swap(0, "00", "111")


if __name__ == "__main__":
    unittest.main()
