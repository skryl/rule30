from itertools import product
from pathlib import Path
from unittest import TestCase

from research.general.counter_branch import counter_branch as cb
from research.general.rule30.rule30 import Row


class CounterBranchTests(TestCase):
    def test_source(self):
        words = [cb.initial(bits) for bits in ("00", "01", "10", "11")]
        self.assertEqual([x ^ words[0] for x in words], [0, 1 << 63, 1 << 62, 3 << 62])
        self.assertTrue(all(x < 1 << 64 for x in words))

    def test_physical_light_cones(self):
        for a, b in product("01", repeat=2):
            data = format(cb.initial(a+b), "064b")[::-1]
            row = Row(data, left=format(cb.WEST, "036b"))
            # Keep the physical window fixed and follow all rays crossing it.
            light = list(row.cone(-4, 100, 110))
            for t, word in enumerate(cb.rows(a+b, 110, 211)):
                for s in range(max(-4, -t), 101):
                    self.assertEqual(light[t][s+4], (word >> (s+t)) & 1)

    def test_gate_and_route(self):
        for a, b in product("01", repeat=2):
            gate, digits = cb.survey(a+b)
            self.assertEqual(gate, int(a == b == "1"))
            self.assertEqual([d.address for d in digits], [8, 114, 6184] if gate else [8, 120, 1705])
            self.assertEqual([d.settled for d in digits], [0, 69, 8315] if gate else [0, 53, 2184])

    def test_single_edit(self):
        for bits in ("00", "01", "10", "11"):
            xs = list(cb.rows(bits, 2))
            ys = list(cb.rows(bits, 2, flip=True))
            self.assertEqual(xs[:2], ys[:2])
            self.assertEqual(xs[2] ^ ys[2], 1 << 64)
            gate, digits = cb.survey(bits, flip=True)
            self.assertEqual(gate, bits != "11")
            self.assertEqual([d.address for d in digits], [8, 114, 6184] if gate else [8, 120, 1705])

    def test_eastern_bits_do_not_set_the_route(self):
        for bits in ("01", "11"):
            x, a = cb.survey(bits)
            y, b = cb.survey(bits, steps=9900, suffix=(1 << 6200)-1)
            self.assertEqual(x, y)
            self.assertEqual([d.address for d in a], [d.address for d in b])

    def test_unequal_writes(self):
        def at(bits):
            return {t: x for t, x in enumerate(cb.rows(bits, 8331)) if t >= 8318}
        x, y = at("00"), at("11")
        for t, k, old in ((8318, 6184, 0), (8330, 6184, 1), (8322, 1705, 1)):
            self.assertEqual((x[t] >> 1705) & 1, old)
            self.assertEqual((y[t] >> k) & 1, old)
            self.assertNotEqual((x[t+1] >> 1705) & 1, (y[t+1] >> k) & 1)

    def test_reverse_and_witnesses(self):
        west, prefix = cb.recover()
        self.assertEqual((len(west), len(prefix)), (36, 64))
        self.assertEqual(cb.bitword(west), cb.WEST)
        self.assertEqual(cb.bitword(prefix), cb.initial("10"))
        root = Path(__file__).resolve().parents[3] / "Rule30"
        references = (root / "CounterBranchWitness.lean").read_text()
        routes = (root / "CounterBranchInput.lean").read_text()
        for mode, phase, cells in cb.witnesses():
            start = 64 if phase is None else (114 if mode else 120)
            self.assertNotIn(0, cells[start:-1])
            self.assertEqual(cells[-1], 0)
            self.assertEqual(cells[-2].bit_count() % 2, 1)
            if phase is None:
                self.assertEqual(len(cells), 114 if mode else 120)
                self.assertIn(hex(cb.bitword(cells)), routes)
            else:
                self.assertEqual(len(cells), 6184 if mode else 1705)
                self.assertIn(hex(cb.bitword(cells)), references)

    def test_invalid_parameters(self):
        for args in (("abc", 2), ("0", 10), ("11", -1), ("11", 12)):
            with self.assertRaises(ValueError):
                cb.survey(*args)
