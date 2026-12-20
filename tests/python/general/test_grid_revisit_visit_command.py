import unittest
from itertools import product

from research.general.grid_revisit import grid_revisit_visit_command as c
from research.general.orbits.orbits import EXE


class VisitCommand(unittest.TestCase):
    def check(self, i, a, opcode, backend="auto"):
        _, tick, bit = c.execute(i, a, opcode, backend=backend)
        self.assertEqual(tick, 165+12*i)
        r = i+a
        self.assertEqual(bit, ((r >> 2) ^ (opcode >> (r % 4))) & 1, (i, a, opcode))

    def test_fields(self):
        # The instruction always occupies ordinary sites 0 through 251.
        rows = [c.install(3, 5, m) for m in range(16)]
        self.assertEqual(len({r.data for r in rows}), 16)
        for r in rows:
            self.assertEqual(r.data[:-r.start], rows[0].data[:-rows[0].start])
            self.assertEqual(r.data[252-r.start:], rows[0].data[252-rows[0].start:])
        for i, a in product((0, 3), (0, 15)):
            r = c.install(i, a, 7)
            self.assertEqual(r.data[-r.start:252-r.start], c.field(c.WORDS[7])[::-1])

    def test_reference(self):
        for m in range(16):
            self.check(m % 3, m//3, m, "python")

    def test_wait(self):
        x = c.install(0, 2, 4)
        self.assertEqual(c.listen(x, 164)[1:], (None, None))
        self.assertEqual(c.listen(x, 165)[1:], (165, None))
        self.assertEqual(c.listen(x, 196)[1:], (165, None))
        self.assertEqual(c.listen(x, 228)[1:], (165, 1))
        for bad in ((-1, 2, 3), (3, -1, 2), (1, 1, 16), (1, 2, -1)):
            with self.assertRaises(ValueError):
                c.install(*bad)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the longer native checks")
    def test_native(self):
        for i, a, m in product(range(4), range(8), range(16)):
            self.check(i, a, m)
        for m in range(16):
            self.check(257, 43, m)
