from collections import defaultdict
from itertools import product
import re
import unittest

from research.transit.actions.transit_actions import action_bits, clock_bits, rank, residue, scan, unrank
from research.transit.factors.transit_factors import decode, encode, extend, pin_conflict, readback, size, sparse
from research.transit.taps.transit_taps import ADVANCE, BLOCKED, CLEAR, ONE, decisions, periods


def flat(width):
    h = clock_bits(width)
    for i in range(1 << (action_bits(width) - h)):
        yield unrank(width, i << h)


class FactorsTest(unittest.TestCase):
    def test_sizes(self):
        for n in range(64):
            count = action_bits(n) - clock_bits(n)
            self.assertEqual(size(n), count)
            self.assertEqual(size(n, ONE), count - n // 2)
            self.assertEqual(size(n, BLOCKED), count - n)

    def test_tables(self):
        for n in range(5):
            expected = set(flat(n))
            for start in {0, (1 << n) - 1}:
                for phase in (CLEAR, ONE, BLOCKED):
                    for i in range(1 << size(n, phase)):
                        table = decode(n, i, phase, start)
                        self.assertEqual(i, encode(table, phase, start))
                        self.assertIn(table, expected)

    def test_controller(self):
        # Independently generate *all* allowed controller/register pairs
        # using explicit iteration of every flat four-cell table.
        tables = list(flat(4))
        for n in (1, 2, 3):
            length = 1 << n
            pairs = defaultdict(set)
            for table in tables:
                controller = tuple(t % length for t in table[:length])
                for initial in range(length):
                    values = range(initial, len(table), length)
                    while True:
                        values = [table[i] for i in values]
                        if values[0] % length == initial:
                            break
                    pairs[controller, initial].add(tuple(y >> n for y in values))

            for controller in flat(n):
                for initial in range(length):
                    count = periods(controller, initial)[-1]
                    phase = CLEAR
                    for bit in decisions(controller, initial):
                        phase = ADVANCE[phase][bit]
                    allowed = {decode(4 - n, i, phase) for i in range(1 << size(4 - n, phase))}
                    self.assertEqual(pairs[controller, initial], allowed)
                    for target in allowed:
                        action = extend(controller, initial, target)
                        rank(action)
                        self.assertEqual(residue(action), 0)
                        for x, y in enumerate(action):
                            self.assertEqual(y % length, controller[x % length])
                        self.assertEqual(readback(action, n, initial), (count, phase, target))

    def test_sparse(self):
        for n in range(11):
            for pattern in product("01", repeat=n):
                layout = "".join(pattern)
                conflict = pin_conflict(layout)
                self.assertEqual(conflict is None, re.search(r"11(?:01)*1", layout) is None)
                if conflict:
                    i, inputs = conflict
                    self.assertEqual(layout[i], "1")
                    self.assertTrue(all(layout[j] == "1" for j in inputs))
                    self.assertEqual(inputs, (inputs[0], *range(inputs[0] + 1, i, 2)))
                else:
                    self.assertLessEqual(2 * layout.count("1"), n + 2)
        for layout in ("", "1", "110", "110011", "1010101"):
            for code in {0, (1 << ((1 << layout.count("1")) - 1)) - 1}:
                table = sparse(layout, code)
                rank(table)
                self.assertEqual(residue(table), 0)
                mask = sum(1 << j for j, c in enumerate(layout) if c == "1")
                self.assertTrue(all((y ^ x) & ~mask == 0 for x, y in enumerate(table)))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            encode((0, 0))
        with self.assertRaises(ValueError):
            encode((0, 2, 1, 3))
        with self.assertRaises(ValueError):
            encode(scan(3, (1,)))
        with self.assertRaises(ValueError):
            extend((1, 2, 3, 0), 0, (1, 0))
        with self.assertRaises(ValueError):
            decode(4, 4096)
        with self.assertRaises(ValueError):
            readback((0, 1), 1, 2)
        with self.assertRaises(ValueError):
            sparse("11", 8)
        with self.assertRaises(ValueError):
            pin_conflict("10x")
