from itertools import product
from pathlib import Path
import re
import unittest

from research.general.grid_revisit import grid_revisit_visit as visit
from research.general.grid_revisit import grid_revisit_visit_pair as pair
from research.general.grid_revisit import grid_revisit_visit_three as reg
from research.general.orbits.orbits import EXE


class PairTest(unittest.TestCase):
    def test_raw_sites(self):
        for k, b, c, d in product(range(8), range(2), range(2), range(2)):
            x = pair.attach(k, b, c, str(d)+"101")
            self.assertEqual((x.start, len(x.data), x.left, x.right), (-43, 44, "0", reg.EAST))
            self.assertEqual(x.data[:6], f"101{d}{c}{b}")
            expected = pair.Event(0, k, b, c, (k+1)%8, d, d ^ (b | c))
            self.assertEqual(pair.replay(k, b, c, 0, suffix=str(d), backend="python"),
                             ("python", (expected,)))

    def test_packed_four_pages(self):
        root = Path(__file__).resolve().parents[3]
        source = (root/"Rule30"/"GridRevisitVisitPairLane.lean").read_text()
        page = int(source.split("def basePage : Nat := ")[1].split()[0], 16)
        delta = [0] + [int(w, 16) for w in re.findall("=> (0x[0-9a-f]+)", source.split("def delta")[1])]
        self.assertEqual(len(delta), 4)
        x = 46
        for n in range(131072):
            if n%64 == 0:
                j = (n//64)%512
                lane = (page >> (42*j+2)) & ((1 << 40)-1)
                self.assertEqual(x, lane ^ (((delta[n//32768] >> (3*j)) & 7) << 37))
            x = visit.feed(x, visit.Q) & ((1 << 40)-1)
        self.assertEqual(x, 46)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for complete returns")
    def test_all_commands_and_data(self):
        for k, b, c in product(range(8), range(2), range(2)):
            engine, (e, f) = pair.replay(k, b, c, reg.PERIOD, suffix="101100")
            self.assertNotEqual(engine, "python")
            self.assertEqual((e.k, e.b, e.c), (k, b, c))
            self.assertEqual((f.tick, f.k, f.b, f.c), (reg.PERIOD, (k+1)%8, *pair.act(k, b, c)))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for complete returns")
    def test_generated_control(self):
        natural = pair.replay(6, 1, 0)[1]
        changed = pair.replay(6, 1, 0, flip_b=1)[1]
        self.assertEqual(natural[:2], changed[:2])
        self.assertEqual([(e.k, e.b, e.c) for e in natural], [(6, 1, 0), (7, 0, 1), (0, 0, 1)])
        self.assertEqual((changed[2].k, changed[2].b, changed[2].c), (0, 1, 0))

    def test_invalid(self):
        for args in ((8, 0, 0), (0, 2, 0), (0, 0, -1), (0, 0, 1, "2")):
            with self.assertRaises(ValueError):
                pair.attach(*args)
        with self.assertRaises(ValueError):
            pair.replay(through=0, flip_b=0, backend="python")


if __name__ == "__main__":
    unittest.main()
