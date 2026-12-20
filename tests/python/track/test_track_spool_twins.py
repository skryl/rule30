"""The eastern Twin panel with two complete, arbitrary instructions."""
from itertools import product
import unittest

from research.track.spool import twins
from research.track.spool.duo import RESET
from research.track.spool.quad import EAST, LEAD, TILE
from research.track.spool.second import transfer


class Twins(unittest.TestCase):
    def test_equal_size(self):
        a, b = twins.example(1, 0, 5), twins.example(2, 0, 5)
        self.assertEqual((a.count, b.count), (12, 12))
        self.assertEqual(b.sizes[0]-a.sizes[0], 4096)
        self.assertEqual((a.controls, b.controls), ((0, 1), (0, 0)))
        self.assertEqual((a.stopped, b.stopped), (True, False))
        self.assertEqual((a.commands, b.commands), ((2, 2), (2, 2)))
        self.assertEqual((a.labels[2].pc, b.labels[2].pc), (3, 2))

    def test_zero_restores(self):
        for y in range(3):
            case = twins.example(0, y)
            self.assertEqual(case.controls, (1, 1))
            self.assertEqual(case.commands, (2, 1))
            self.assertEqual(case.labels[1], (2, 0, y))
            self.assertEqual(case.labels[2], (2, 1, y))

    def test_instructions(self):
        def op(name):
            return (name, 1, 1) if name.startswith("dec") else (name, 1)

        def step(name, x, y):
            i = int(name.endswith("Y"))
            counts = [x, y]
            counts[i] = max(0, counts[i]+(1 if name.startswith("inc") else -1))
            return tuple(counts)

        ops = ("incX", "incY", "decX", "decY")
        for a, b, x, y in product(ops, ops, range(3), range(2)):
            table = op(a), op(b)
            left = twins.bank(x, y, 6)
            # Unrelated token order and different padding on the right.
            right = twins.bank(x, y, 7)[::-1]
            result = twins.replay(table, 0, left, right)
            after = step(a, x, y)
            self.assertEqual(result.labels[1][1:], after)
            self.assertEqual(result.labels[2][1:], step(b, *after))

    def test_compact_interpreter_states(self):
        for pc in (1, 3, 61):
            for x in (1, 2):
                result = twins.example(x, 1, 6, pc)
                self.assertEqual(result.labels[0], (pc, x, 1))
        self.assertEqual(twins.example(2, 0, 5, 3).labels[2], (5, 0, 0))

    def test_masks(self):
        # For these shortened neutral panels check *every* physical site
        # without skipping transfers. Both seam taps use the same strip.
        layout = twins.Layout(twins.rows(twins.DEMO))
        for x in (0, 1, 2):
            u = twins.bank(x, 0, 5)
            _, tags = twins.symbols(0, u, u)
            records = tuple(twins.records(layout, 0, tags, len(u)))
            width = 304*2*(layout.B//2)+76
            length = len(tags)*width
            body = list(LEAD[0])
            for g in (0, 1):
                if g:
                    body.extend(RESET)
                for t in tags:
                    for j in range(layout.B//2):
                        body.extend(TILE[int(j == t)]*2)
                    body.extend(twins.gate(layout, 0, g, t))
            mid = transfer(EAST[:5], tuple(body))[1]
            end = transfer(EAST[5:], mid)[1]
            for g, panel in enumerate(records):
                z = 8+g*(length+len(RESET))
                seam = z+len(u)*width
                self.assertEqual(mid[seam+6], panel.first)
                self.assertEqual(end[seam+12], panel.second)
                for j, (s, lo, hi) in enumerate(panel.slots):
                    i = z+j*width+304*(2*s+1)
                    self.assertEqual(mid[i+76*lo+33], 1)
                    self.assertEqual(end[i+76*((-lo-2*hi) % 4)+35], 1)


if __name__ == "__main__":
    unittest.main()
