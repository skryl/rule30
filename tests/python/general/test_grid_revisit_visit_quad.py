from itertools import product
from pathlib import Path
import re
import unittest

from research.general.grid_revisit import grid_revisit_visit_quad as quad
from research.general.grid_revisit import grid_revisit_visit_three as reg
from research.general.orbits.orbits import EXE, sample


class QuadTest(unittest.TestCase):
    def test_register_and_period(self):
        for k in range(8):
            for data in product(range(2), repeat=4):
                _, (entry,) = quad.replay(k, *data, 0, backend="python")
                self.assertEqual(entry, quad.Event(0, k, data))
                out = data
                for j in range(16):
                    out = quad.act((k+j)%8, *out)
                self.assertEqual(out, (*data[:3], 1-data[3]))

    def test_multiplexer(self):
        for b, c, d, e in product(range(2), repeat=4):
            u = quad.act(1, b, c, d, e)
            self.assertEqual(u, (1-b, c, 1-d, e ^ ((1-d) | b)))
            self.assertEqual(quad.act(2, *u), (1-b, c, d ^ (1-c), e ^ (d if b else c)))
            self.assertEqual(quad.act(2, *u[:2], d, u[3])[3], 1-quad.act(2, *u)[3])

    def test_packed_inputs(self):
        root = Path(__file__).resolve().parents[3]
        src = (root/"Rule30"/"GridRevisitVisitQuadLane.lean").read_text()
        base = int(src.split("def basePage : Nat := ")[1].split()[0], 16)
        delta = [int(w, 16) for w in re.findall("=> (0x[0-9a-f]+)", src.split("def delta")[1])]
        self.assertEqual(quad.certificate(), (base, delta))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for complete returns")
    def test_all_raw_returns(self):
        for k in range(8):
            for data in product(range(2), repeat=4):
                row = quad.install(k, *data, suffix="1001")
                t = reg.PERIOD
                _, (out,) = sample(row, [(t, t-41, 9)])
                self.assertEqual(reg.read(out[4:]), (k+1)%8)
                self.assertEqual(tuple(map(int, out[3::-1])), quad.act(k, *data))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the intervention")
    def test_raw_mux(self):
        for b in range(2):
            natural = quad.replay(1, b, 0, 1, 0)[1]
            altered = quad.replay(1, b, 0, 1, 0, flip_d=1)[1]
            self.assertEqual(natural[:2], altered[:2])
            self.assertEqual(natural[2].data[-1], b)
            self.assertEqual(altered[2].data[-1], 1-b)


if __name__ == "__main__":
    unittest.main()
