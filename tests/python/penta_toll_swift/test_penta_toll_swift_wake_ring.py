import unittest
from itertools import product

from research.general.orbits.orbits import sample
from research.penta_toll_swift.bell.penta_toll_swift_bell import orbit, seed
from research.penta_toll_swift.wake_ring.penta_toll_swift_wake_ring import (
    HIGH, LOW, SOURCE, block, cell, change, operation, replay, site,
)


def receiver(bits):
    return int(bits[9] != bits[1]), int(bits[8] != bits[0])


class WakeRingTests(unittest.TestCase):
    def test_all_states(self):
        states = set(product(range(2), repeat=2))
        for b in (0, 1):
            _, rows = orbit(0, 1, b, 1500)
            other = change(rows, SOURCE, LOW)
            for start in range(610, 1481):
                r = block(rows, start)
                self.assertEqual(set(r), states)
                self.assertEqual(r[0], (cell(rows, start+20, LOW), cell(rows, start+20, HIGH)))
                if start >= 942:
                    self.assertEqual(set(block(other, start)), states)

    def test_both_uses(self):
        for b, flip in product(range(2), repeat=2):
            r = replay(b, flip)
            v = b ^ flip
            self.assertEqual(r.source, 1-v)
            self.assertEqual([op.tick for op in r.uses], [1010, 1020])
            self.assertEqual([op.arrival for op in r.uses], [1875, 1895])
            self.assertEqual([op.left for op in r.uses], [-874, -884])
            self.assertEqual([op.output for op in r.uses], [v, 1-v])
            self.assertEqual([op.channels for op in r.uses], [(0, v), (0, 1-v)])
            self.assertEqual(len(r.changes), (239, 264)[b])
            self.assertTrue({1875, 1895} <= set(r.changes))

    def test_full_cones(self):
        for b, flip in product(range(2), repeat=2):
            r = replay(b, flip)
            changes = [(722, -607)] if flip else []
            req = [(722, -607, 1)]
            for op in r.uses:
                req.extend([(op.tick, op.left-21, 24), (op.tick+1, op.left+1, 1)])
            req.extend((op.arrival, -9, 10) for op in r.uses)
            raw = sample(seed(0, 1, b), req, "python", flips=changes)[1]
            self.assertEqual(int(raw[0]) ^ flip, r.source)
            for h, op in enumerate(r.uses):
                bits = raw[1+2*h]
                self.assertEqual(int(bits[0]), op.lower)
                self.assertEqual(tuple(map(int, bits[-3:])), (op.control, op.middle, op.stored))
                self.assertEqual(int(raw[2+2*h]), op.output)
                self.assertEqual(receiver(raw[5+h]), op.channels)

    def test_control_and_output_changes(self):
        for b, flip in product(range(2), repeat=2):
            r = replay(b, flip)
            changes = [(722, -607)] if flip else []
            for op in r.uses:
                for extra, expected in (((op.tick, op.left), op.control_change),
                                        ((op.tick+1, op.left+1), op.output_change)):
                    req = [(op.arrival, -9, 10)]
                    raw = sample(seed(0, 1, b), req, "python", flips=changes+[extra])[1][0]
                    self.assertEqual(receiver(raw), expected)
                    self.assertEqual(expected, (0, 1-op.output))

    def test_recurrence(self):
        for b in (0, 1):
            r = replay(b, through=6000)
            self.assertEqual(r.delay, 220)
            self.assertTrue({1010, 1020} <= set(r.control_ticks))
            self.assertLessEqual(max(y-x for x, y in zip(r.control_ticks, r.control_ticks[1:])), 23)
            _, rows = orbit(0, 1, b, 6000)
            other = change(rows, SOURCE, LOW)
            for t in range(942, 5996):
                self.assertEqual(cell(other, t, HIGH-1), 0)
                self.assertEqual(cell(other, t, HIGH-2), cell(rows, t+5, HIGH-2))
                self.assertNotEqual(cell(other, t, LOW), cell(rows, t, LOW))

    def test_masked_change(self):
        _, rows = orbit(0, 1, 0, 1600)
        op = operation(rows, 611)
        self.assertEqual(op.channels, (1, 1))
        self.assertEqual(op.control_change, (1, 0))
        self.assertTrue(any(op.control_change))

    def test_invalid(self):
        self.assertEqual(site(SOURCE, LOW), -607)
        for call in (lambda: replay(2), lambda: replay(1, through=1894),
                     lambda: change([0], 1, 0), lambda: operation([0], 1000)):
            with self.assertRaises(ValueError):
                call()


if __name__ == "__main__":
    unittest.main()
