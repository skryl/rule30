import re
import unittest
from itertools import product

from research import REPO_ROOT
from research.general.grid_revisit import grid_revisit_visit_write as w
from research.general.orbits.orbits import EXE


class Write(unittest.TestCase):
    def check(self, i, a, opcode, backend="auto"):
        before, after = w.execute(i, a, opcode, backend=backend)[1]
        other, result = w.execute(i, a, opcode, invert=True, backend=backend)[1]
        self.assertEqual(int(before, 2) ^ int(other, 2), 32)
        self.assertEqual(int(after, 2) ^ int(result, 2), 32)
        self.assertEqual(int(before, 2) ^ int(after, 2),
                         ((opcode >> ((a+i) % 4)) & 1) << 5, (i, a, opcode))
        self.assertEqual(int(before, 2), w.side(0, 0, a+i) % 64)

    def test_plates(self):
        data = REPO_ROOT.joinpath("Rule30/GridRevisitVisitWriteData.lean").read_text()
        self.assertEqual(tuple(re.findall('parse "([01]+)"', data)), w.WORDS)
        self.assertEqual(len(set(w.WORDS)), 16)
        for code in w.WORDS:
            self.assertEqual(len(w.field(code)), 428)

    def test_reference(self):
        for m in range(16):
            self.check(m % 3, m//3, m, "python")

    def test_fields(self):
        r = w.install(2, 11, 7)
        for m in range(16):
            x = w.install(2, 11, m)
            self.assertEqual(x.start, r.start)
            self.assertEqual(x.data[:-x.start], r.data[:-r.start])
            self.assertEqual(x.data[428-x.start:], r.data[428-r.start:])
            y = w.install(2, 11, m, invert=True)
            self.assertEqual([i+r.start for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b],
                             [-6])
        for bad in ((-1, 0, 3), (3, -1, 0), (3, 0, 16), (0, 0, -1)):
            with self.assertRaises(ValueError):
                w.install(*bad)

    def test_intervention(self):
        for i in (0, 5):
            r = w.install(i, 2, 8)
            before, after = w.observe(r, 12*i)[1]
            for dt in (0, 1, 177, 323):
                t = 12*i+dt
                v, b = w.observe(r, 12*i, flip=(t, t-6))[1]
                self.assertEqual(before, v)
                self.assertEqual(int(after, 2) ^ int(b, 2), 32)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the longer native checks")
    def test_native(self):
        for i, a, m in product(range(4), range(8), range(16)):
            self.check(i, a, m)
        for m in range(16):
            self.check(257, 43, m)
