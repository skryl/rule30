from itertools import product
from unittest import TestCase

from research.double.live_route.double_live_route import DETECTOR, address, install, replay, train_x, train_y
from research.general.orbits.orbits import sample

TABLES = tuple(product((False, True), repeat=3))


class LiveRouteTest(TestCase):
    def test_literal(self):
        self.assertEqual(DETECTOR, "0" + "01"*62 + "1000")

    def test_all_predicates(self):
        # The fixed alarm is checked every tick, including the six
        # possible misaligned starts per depth and the blank tail.
        for x, y in ((0, 0), (0, 1), (1, 0), (1, 2), (2, 1), (1, 1)):
            for m in TABLES:
                masks = (m,) * (x+1)
                row = install(masks, x, y, 0xC123)
                depths = max(x, y)+2
                n = min(x, y)
                slot = (x >= y) + (x > y)
                tick = address(n, slot)[0]+1
                for edited in (False, True):
                    result = replay(row, depths, "python", flip=(n, slot) if edited else None)
                    self.assertEqual(result.enables, masks + (TABLES[0],)*(depths-x-1))
                    self.assertEqual(result.hits, (tick,) if m[slot] != edited else ())

    def test_whole_state(self):
        # Even at a nonterminal depth or a disabled test, changing one
        # enable agrees with rerunning the altered program on the entire
        # possible support of the difference.
        masks = (TABLES[5], TABLES[2], TABLES[7])
        row = install(masks, 2, 1, 0x5403)
        for n, slot in product(range(3), range(3)):
            new = [list(bits) for bits in masks]
            new[n][slot] = not new[n][slot]
            target = install(new, 2, 1, 0x5403)
            tick, cell = address(n, slot)
            left = row.start-tick
            windows = [(tick, left, len(row.data)+2*tick), (tick+192, -200, 256)]
            _, (before, after) = sample(row, windows, "python", flip=(tick, cell))
            _, (changed, expected) = sample(target, windows, "python")
            differences = [left+i for i, (a, b) in enumerate(zip(before, changed)) if a != b]
            self.assertEqual(differences, [cell])
            self.assertEqual(after, expected)
            original = replay(row, 4, "python", flip=(n, slot))
            self.assertEqual(original.hits, replay(target, 4, "python").hits)

    def test_independent_words(self):
        self.assertEqual(train_x((TABLES[5], TABLES[2]), 1), "111011101001101000")
        self.assertEqual(train_y(1), "100110110000100100")
        with self.assertRaises(ValueError):
            train_x([], 0)
        with self.assertRaises(ValueError):
            train_x([(True, False, 2)], 0)
        with self.assertRaises(ValueError):
            train_y(-1)
