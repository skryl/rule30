import unittest

from research.general.grid_revisit import grid_revisit_visit_quad_meet as meet
from research.general.grid_revisit import grid_revisit_visit_quad_meet_loop as loop
from research.general.orbits.orbits import EXE


class LoopTest(unittest.TestCase):
    def test_repeated_branch(self):
        ops = tuple(loop.Op(0, 1, i, 0) for i in (3, 1, 2, 1))
        j = loop.minimum(ops)
        for flip, states, gates, markers in (
            (None, (0, 3, 0, 2, 0), "0101", "1010"),
            (0, (0, 0, 1, 0, 1), "0010", "0101"),
            (2, (0, 3, 0, 0, 1), "0100", "1001"),
        ):
            out = loop.replay(0, j, ops, flip_at=flip)
            self.assertEqual(out.counts, states)
            self.assertEqual((out.gates, out.markers), (gates, markers))
            self.assertTrue(all(n == j+i for i, n in out.outer))
            self.assertGreater(out.outer[-1][0], 70)
            if EXE.is_file():
                self.assertNotEqual(out.engine, "python")

    def test_thresholds_and_mask(self):
        ops = [loop.Op(2, 1, 1, 3), loop.Op(1, 1, 2, 4), loop.Op(2, 0, 1, 0)]
        j = loop.minimum(ops)
        left, right = [loop.install(h, j, ops) for h in (2, 3)]
        w = meet.width(2)
        self.assertEqual(left.data[:-w], right.data[:-w])
        self.assertNotEqual(left.data[-w:], right.data[-w:])
        self.assertEqual(loop.replay(2, j, ops).counts, (2, 1, 2, 1))
        self.assertEqual(loop.replay(3, j, ops).counts, (3, 3, 4, 1))

    def test_reference_and_empty(self):
        self.assertEqual(loop.replay(3, 0, ()).counts, (3,))
        ops = [loop.Op(0, 1, 0, 1)]
        j = loop.minimum(ops)
        slow = loop.replay(1, j, ops, backend="python")
        self.assertEqual(slow.engine, "python")
        self.assertEqual(slow[1:], loop.replay(1, j, ops)[1:])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            loop.Op(0, 2, 1, 0)
        ops = [loop.Op(1, 1, 1, 0)]
        j = loop.minimum(ops)
        with self.assertRaises(ValueError):
            loop.replay(0, j, ops)
        with self.assertRaises(ValueError):
            loop.replay(1, j-1, ops)
        with self.assertRaises(ValueError):
            loop.replay(1, j, ops, flip_at=1)


if __name__ == "__main__":
    unittest.main()
