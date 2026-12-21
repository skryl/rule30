import os
import unittest

from research.general.grid_revisit import grid_revisit_majority_split as split
from research.general.lamp_stop.borrow_script import Op, Sub


@unittest.skipUnless(split.store.EXE.is_file(), "requires the native orbit_fast runner")
class SplitTests(unittest.TestCase):
    def check(self, z, command, b):
        g, u = (command >> b) & 1, (command >> (2+b)) & 1
        self.assertEqual(z.reads, f"{g}{u}{g ^ u}")
        for q, word in enumerate(z.counter):
            self.assertEqual(int(word[::-1], 2), (g+2*u+q) % 4)
        if z.carry is not None:
            self.assertEqual(z.carry[:2], f"{g}{u}")
            self.assertEqual(int(z.carry[3]), int(z.carry[2]) ^ (g & u))

    def test_every_function(self):
        workspaces = set()
        phases = {}
        for command in range(16):
            for bits, b in (("11", 0), ("10", 1)):
                z = split.replay(bits, command, program="AS")
                self.assertEqual(z.generated, b)
                self.check(z, command, b)
                workspaces.add(z.workspace)
                phases.setdefault(z.reads[:2], set()).add(z.phase)
        self.assertEqual(len(workspaces), 2)
        self.assertEqual(len(phases), 4)
        self.assertTrue(all(len(a) == 1 for a in phases.values()))
        self.assertEqual(len(set.union(*phases.values())), 4)

    def test_flip(self):
        for b, bits in enumerate(("11", "10")):
            z = split.replay(bits, 10, program="AS", flip="generated")
            self.assertEqual(z.generated, b)
            self.check(z, 10, 1-b)

    def test_prior_instructions(self):
        for word, b in (("0000", 1), ("0010", 0)):
            for command in (1, 6, 14):
                z = split.replay("11", command, word, (Op(6, 1), Sub("00")),
                                 r=5, wait=11, program="AS")
                self.assertEqual(z.generated, b)
                self.check(z, command, b)

    @unittest.skipUnless(os.environ.get("RULE30_SHIFT_STORE"), "requires RULE30_SHIFT_STORE")
    def test_weighted(self):
        for b, bits in enumerate(("00", "10")):
            z = split.replay(bits, 14, weights=(1, 2), r=3)
            self.assertEqual(z.generated, b)
            self.check(z, 14, b)

    @unittest.skipUnless(os.environ.get("RULE30_SHIFT_UPPER"), "requires RULE30_SHIFT_UPPER")
    def test_long_slide(self):
        z = split.replay("10", 14, program="AS", upper=True)
        self.assertEqual(z.generated, 1)
        self.check(z, 14, 1)


if __name__ == "__main__":
    unittest.main()
