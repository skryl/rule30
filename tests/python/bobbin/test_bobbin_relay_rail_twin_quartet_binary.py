from itertools import permutations, product
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twin_quartet_binary import (
    ACTIONS, SPAN, choose, initial, literal, observe, pairs, pins, port,
)
from research.general.orbits.orbits import EXE


class TestQuartetBinary(TestCase):
    def test_positive_copies(self):
        lo, hi = map(lambda bit: int(literal(bit), 2), "01")
        self.assertEqual(hi ^ lo, (1 << 222) | (1 << 225))
        self.assertEqual(hi | lo, hi)
        for j in range(4):
            rows = [initial("0"*j+bit+"01", 1, 0) for bit in "01"]
            self.assertEqual(rows[0].left, rows[1].left)
            a, b = rows[0].data, rows[1].data
            self.assertEqual(len(a), len(b))
            sites = {i+rows[0].start for i, (x, y) in enumerate(zip(a, b, strict=True)) if x != y}
            self.assertEqual(sites, set(pins(j)))
            self.assertTrue(all(x <= y for x, y in zip(a, b, strict=True)))

    def test_generators_and_period(self):
        if not EXE.is_file():
            self.skipTest("build orbit_fast to replay the long words")
        for data, flag in product(range(2), repeat=2):
            row = initial("011010", data, flag, "10")
            self.assertEqual(len(row.left), 2*SPAN)
            _, samples = observe(row, 12)
            state = "ABCD"[2*data+flag]
            expected = [(0, state)]
            for command in "011010"+"10"*3:
                state = ACTIONS[int(command)]["ABCD".index(state)]
                expected.append((0, state))
            self.assertEqual(samples, expected)
        self.assertEqual(port(1), (2856, 3849))

    def test_all_pairs(self):
        targets = ["".join(v) for v in permutations("ABCD")]
        self.assertEqual(set(pairs()), set(product(targets, repeat=2)))
        for a, b in pairs():
            low, high = choose(a, b, 0), choose(a, b, 1)
            self.assertEqual(len(low), 11)
            self.assertTrue(all(x <= y for x, y in zip(low, high, strict=True)))
            for word, image in ((low, a), (high, b)):
                r = "ABCD"
                for bit in word:
                    r = "".join(ACTIONS[int(bit)]["ABCD".index(s)] for s in r)
                self.assertEqual(r, image)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            choose("AAAA", "ABCD", 0)
        with self.assertRaises(ValueError):
            initial("2", 1, 1)
        with self.assertRaises(ValueError):
            initial("", 1, 1, "")
        with self.assertRaises(ValueError):
            pins(-1)
