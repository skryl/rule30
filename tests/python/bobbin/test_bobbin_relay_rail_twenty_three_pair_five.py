import unittest
from itertools import product

from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_five import (
    LEVER, MODES, TABLES, TRIPLES, assemble, closure, compose, observe, reference,
)


class TestFive(unittest.TestCase):
    def replay(self, mode, word):
        row, cuts = assemble(mode, word)
        _, states = observe(row, cuts)
        self.assertEqual(states, reference(mode, word))
        self.assertEqual(len(row.data), cuts[-1].ray)
        return int(row.data, 2), cuts

    def test_rank(self):
        self.assertEqual(len(closure(TABLES)), 3125)
        self.assertEqual(len(closure({k: TABLES[k] for k in "SC"})), 120)
        self.assertEqual(len(closure(LEVER)), 120)
        self.assertEqual(len(closure(TRIPLES)), 120)
        self.assertEqual(len(set(TABLES["M"])), 4)
        for bit in "01":
            self.assertEqual(compose(compose(LEVER[bit], LEVER["0"]), LEVER["1"]),
                             TRIPLES[bit])

    def test_all_steps(self):
        for mode in ("tables", "lever"):
            starts = {}
            for table, w in closure(MODES[mode]).items():
                starts.setdefault(table[2], w)
            self.assertEqual(len(starts), 5)
            for p, start in starts.items():
                for key, g in MODES[mode].items():
                    with self.subTest(mode=mode, p=p, key=key):
                        _, cuts = self.replay(mode, start+key)
                        self.assertEqual(reference(mode, start+key)[-1], int(g[int(p)]))
                        if mode == "lever":
                            self.assertEqual(cuts[-1].tick, 232*(len(start)+1))
                            self.assertEqual(cuts[-1].ray, 16+354*(len(start)+1))
        self.replay("tables", "")
        self.replay("lever", "00111001101")

    def test_controlling_pin(self):
        a, _ = self.replay("lever", "00110")
        b, _ = self.replay("lever", "10110")
        self.assertEqual(a ^ b, 1 << 16)

    def test_spacer_and_literal_isolation(self):
        values = {}
        for a, b in product("01", repeat=2):
            bits, cuts = self.replay("fast", a+b)
            self.assertEqual([p.tick for p in cuts], [0, 6960, 7656])
            self.assertEqual([p.ray for p in cuts], [16, 10822, 11884])
            self.assertEqual((bits >> 16) & 1, int(a))
            self.assertEqual((bits >> 10822) & 1, int(b))
            values[a+b] = bits
        # No cell combines the two variables. The second can occur
        # more than once, and both polarities of that literal occur.
        self.assertEqual(values["00"] ^ values["10"], 1 << 16)
        self.assertEqual(values["01"] ^ values["11"], 1 << 16)
        self.assertTrue(values["00"] & ~values["01"])
        self.assertTrue(values["01"] & ~values["00"])

    def test_invalid(self):
        for mode, word in [("unknown", ""), ("tables", "B"), ("lever", "2")]:
            with self.assertRaises(ValueError):
                assemble(mode, word)


if __name__ == "__main__":
    unittest.main()
