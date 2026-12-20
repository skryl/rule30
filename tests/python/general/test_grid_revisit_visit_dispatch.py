from pathlib import Path
import unittest

from research.general.grid_revisit import grid_revisit_visit as visit
from research.general.grid_revisit import grid_revisit_visit_dispatch as gate
from research.general.orbits.orbits import EXE


class DispatchTest(unittest.TestCase):
    def test_lanes(self):
        root = Path(__file__).resolve().parents[3]
        source = (root/"Rule30"/"GridRevisitVisitDispatchLane.lean").read_text()
        packed = int(source.split("def seeds : Nat := ")[1].split()[0], 16)
        states = gate.checkpoints()
        self.assertEqual(len(states), 512)
        self.assertEqual(packed, sum(v << (40*i+2) for i, v in enumerate(states)))

    def test_all_carries(self):
        for s, offset in enumerate(gate.WHICH):
            for k in range(4):
                i = 5+k
                a = 8192*k+offset-17-i
                _, r = gate.replay(i, a, trim=True, backend="python")
                self.assertEqual((r.selector, r.socket), (s, gate.SOCKET))
                self.assertEqual((r.marker, r.gate), (gate.data(s), 1-s))
                self.assertEqual((r.operand, r.output), (k, (k+1-s) % 4))
                self.assertEqual(r.inverted_high, 1 ^ (r.output >> 1))
                self.assertEqual(r.suffix & 1, s)
                self.assertEqual(r.retained, a+17+i)
                _, f = gate.replay(i, a, trim=True, backend="python", flip=True)
                self.assertEqual(f.operand, k)
                self.assertEqual(f.socket, r.socket)
                self.assertEqual(f.marker, gate.data(1-s))
                self.assertEqual(f.gate, s)
                self.assertEqual(f.output, r.output ^ (2 if s == 0 else 0))
                self.assertIsNone(f.retained)

    def test_full_board(self):
        for a in (250, 2353):
            full = gate.replay(5, a, backend="python")[1]
            self.assertEqual(gate.replay(5, a, trim=True, backend="python")[1], full)
            self.assertEqual(full.retained, a+22)
            x, y = visit.input(5, a, 3, 1), gate.prefix(5, a)
            self.assertTrue(x.data.endswith(y.data))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the packed runner")
    def test_native(self):
        full = gate.replay(5, 10545, digits=16)[1]
        self.assertEqual(full.retained, 10567)
        self.assertEqual((full.operand, full.output), (1, 2))
        self.assertEqual(full.output, gate.replay(5, 10545, trim=True)[1].output)

    def test_bad_inputs(self):
        with self.assertRaises(ValueError):
            gate.replay(5, 249)
        with self.assertRaises(ValueError):
            gate.replay(5, 250, trim=True, digits=16)
        with self.assertRaises(ValueError):
            gate.decode(0, 5, 16)


if __name__ == "__main__":
    unittest.main()
