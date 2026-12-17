"""Autonomous word rewrites and a history-free five-cell alarm."""
from collections import Counter
import unittest

from research.general.lamp_steer import lamp_steer as gate
from research.quick_library.steer.quick_library_steer import strip


class LampSteer(unittest.TestCase):
    def test_logic_family(self):
        self.assertEqual(gate.validate(), {29: 442, 30: 490, 36: 1116})
        for g in range(256):
            base = gate.image(g, 0)
            for a in range(8):
                mask = sum((a >> i & 1) << j for i, j in enumerate((140, 142, 143)))
                self.assertEqual(gate.image(g, a) ^ base, mask)
                self.assertEqual(gate.image(g, a, 233) >> 448, 233)

    def test_parity(self):
        readings = [gate.replay(0x96, a) for a in range(8)]
        self.assertEqual([r.alarm for r in readings], [None, 581, 695, None, 581, None, None, 581])
        self.assertEqual({r.flags for r in readings}, {"00", "01", "11"})
        self.assertEqual({r.decision for r in readings}, {330, 341, 407})
        self.assertEqual([r.column for r in readings], [None, 573, 683, None, 573, None, None, 573])

    def test_actual_orbits(self):
        counts = Counter()
        for g in range(256):
            for a in range(8):
                r = gate.replay(g, a)
                self.assertEqual(r.alarm is not None, bool(g >> a & 1))
                counts[r.alarm] += 1
        self.assertEqual(counts, {None: 1024, 581: 490, 695: 534})

    def test_unrelated_suffixes(self):
        for high in (1, (1 << 378)-1, 0xf5a8fc9aeba5 << 160):
            for g in (0, 0x80, 0x96, 0xca, 0xe8, 255):
                for a in (0, 2, 7):
                    self.assertEqual(gate.replay(g, a, high), gate.replay(g, a))

    def test_two_single_cell_comparisons(self):
        for g in (0, 0x96, 0xe8, 255):
            for a in range(8):
                r = gate.replay(g, a, 0xba21)
                first = gate.probe(g, a, 79, 0xba21)
                second = gate.probe(g, a, 84, 0xba21)
                self.assertEqual(first is not None, r.flags[0] == "1")
                self.assertEqual(second is not None, r.passes == 36)
                self.assertTrue(any((t is None) != (r.alarm is None) for t in (first, second)))

    def test_minimal_width(self):
        self.assertEqual({strip(i, 4) for i in range(137)}, {f"{x:04b}" for x in range(16)})
        self.assertNotIn(gate.PATTERN, {strip(i, 5) for i in range(137)})

    def test_range(self):
        for g, a, high in [(256, 0, 0), (1, 8, 0), (0, 0, -1)]:
            with self.assertRaises(ValueError):
                gate.image(g, a, high)
        with self.assertRaises(ValueError):
            gate.probe(1, 2, 83)
