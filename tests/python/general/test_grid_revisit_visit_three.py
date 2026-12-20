from pathlib import Path
import unittest

from research.general.grid_revisit import grid_revisit_visit as visit
from research.general.grid_revisit import grid_revisit_visit_three as reg
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row


class RegisterTest(unittest.TestCase):
    def test_only_three_variable_sites(self):
        for k in range(8):
            x = reg.compact(k)
            self.assertEqual((x.start, len(x.data), x.left, x.right),
                             (-37, 38, "0", "01101001010011010011"))
            self.assertEqual(x.data[5:25], reg.MARK)
            self.assertEqual(reg.read(x.data[:5]), k)
            for j in range(3):
                y = reg.compact(k ^ (1 << j))
                self.assertEqual([i for i in range(-37, 1) if x[i] != y[i]], [-33-2*j])

    def test_open_exteriors(self):
        for k in range(8):
            for left, right in [("0", "0"), ("1", "1010"), ("011", "11010100")]:
                row = Row(reg.compact(k).data[:25], -37, left, right)
                _, out = sample(row, [(5, -32, 5)], "python")
                self.assertEqual(reg.read(out[0]), (k+1)%8)
            self.assertEqual(reg.replay(k, 0, backend="python")[1],
                             (reg.Step(0, k, (k+1)%8),))

    def test_packed_certificate(self):
        root = Path(__file__).resolve().parents[3]
        source = (root/"Rule30"/"GridRevisitVisitThreeLane.lean").read_text()
        packed = int(source.split("def firstPage : Nat := ")[1].split()[0], 16)
        x = 46
        for n in range(65536):
            if n%64 == 0:
                v = (packed >> (40*((n//64)%512)+2)) & ((1 << 38)-1)
                self.assertEqual(x, v ^ ((n//32768) << 37))
            x = visit.feed(x, visit.Q) & ((1 << 38)-1)
        self.assertEqual(x, 46)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the long return")
    def test_all_eight_successors(self):
        for k in range(8):
            engine, reports = reg.replay(k, reg.PERIOD)
            self.assertNotEqual(engine, "python")
            self.assertEqual(reports, (reg.Step(0, k, (k+1)%8),
                                       reg.Step(reg.PERIOD, (k+1)%8, (k+2)%8)))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for post-write replay")
    def test_write_then_reuse(self):
        for v in (7, 4, 2, 1):
            _, steps = reg.replay(5, 2*reg.PERIOD, write=(0, v))
            self.assertEqual(steps, (reg.Step(0, 5, 6), reg.Step(reg.PERIOD, v, (v+1)%8),
                                     reg.Step(2*reg.PERIOD, (v+1)%8, (v+2)%8)))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            reg.compact(-1)
        with self.assertRaises(ValueError):
            reg.read("10111")
        with self.assertRaises(ValueError):
            reg.replay(0, 0, write=(0, 6), backend="python")


if __name__ == "__main__":
    unittest.main()
