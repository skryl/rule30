import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_boundary_pulse as nand
from research.general.grid_revisit import grid_revisit_visit_quad_meet as meet
from research.general.grid_revisit import grid_revisit_visit_quad_meet_nand as gate
from research.general.orbits.orbits import EXE


class MeetNandTest(unittest.TestCase):
    def test_both_threshold_results_and_intervention(self):
        operands = "111001" if EXE.is_file() else "1"
        j = gate.minimum(len(operands))
        for h in (2, 3):
            for b in (0, 1):
                for flip in (False, True):
                    out = gate.replay(h, j, 2, b, operands, flip=flip)
                    result = b * (h > 2)
                    launch = result ^ flip
                    self.assertEqual(out.contact, b)
                    self.assertEqual(out.gate, result)
                    self.assertEqual(out.launch, launch)
                    self.assertEqual(out.marker, 1-launch)
                    self.assertEqual(out.accumulators, nand.oracle(1-launch, operands))
                    self.assertEqual(out.outer[:2], ((0, j), (2, j+2)))
                    self.assertTrue(all(j+i == n for i, n in out.outer))
                    if EXE.is_file():
                        self.assertNotEqual(out.engine, "python")

    def test_distinct_inputs_common_receiver(self):
        h, k, b = 5, 5, 1
        w = meet.width(h)
        j = gate.minimum(1)
        a = gate.install(h, j, k, b, "0")
        c = gate.install(h+1, j, k, b, "0")
        self.assertEqual(a.start, c.start)
        self.assertEqual(a.data[:-w], c.data[:-w])
        self.assertNotEqual(a.data[-w:], c.data[-w:])
        self.assertEqual((a.left, a.right), (c.left, c.right))

    def test_initial_single_pin(self):
        a, b = [gate.install(2, 4, 0, v, "") for v in (0, 1)]
        self.assertEqual([i for i in range(a.start, 1) if a[i] != b[i]], [-meet.width(2)-29])

    def test_reference(self):
        for flip in (False, True):
            for b in (0, 1):
                out = gate.replay(0, 3, 0, b, "", flip=flip, backend="python")
                self.assertEqual(out.engine, "python")
                self.assertEqual(out.gate, 0)
                self.assertEqual(out.accumulators, str(int(not flip)))

    def test_invalid(self):
        for args in ((-1, 3, 0, 0, ""), (0, 3, 0, 2, ""), (0, 3, 1, 0, ""),
                     (4, 1, 3, 1, "1"), (1, 22, 0, 0, "2")):
            with self.assertRaises(ValueError):
                gate.install(*args)


if __name__ == "__main__":
    unittest.main()
