import unittest

from research.transit.instruction.transit_instruction import ROOT
from research.transit.junction.transit_junction import (EDGE, STEP, address, check_markers, clock, initial, intervention,
                              marker, plan, program, read, state, verify)


class JunctionTest(unittest.TestCase):
    def test_all_phases(self):
        self.assertEqual(len({initial(g) for g in range(16)}), 16)
        for g in range(16):
            self.assertEqual({state(g, n) for n in range(8)}, set(range(8)))
            for n in range(64):
                a = state(g, n)
                answer = (a >> 2) ^ (g >> (a & 3) & 1)
                self.assertEqual(answer, 1-n % 2)
                self.assertEqual((n+1)//8, n//8+int((a & 3) == 3 and not answer))

    def test_markers(self):
        for g in range(16):
            self.assertEqual(program(initial(g)), g)
            self.assertTrue(marker(initial(g)))
        check_markers(8, 4)

    def test_direct(self):
        rows = verify(8, range(8), "python")
        self.assertEqual(address(8), 34)
        self.assertEqual(len(clock(8, False)), 16)
        n = 7
        p = plan(8, n)
        self.assertEqual(p.launch, (n+1)*STEP)
        self.assertEqual(read(rows[p.load], address(8)-3), 7)
        self.assertEqual(read(rows[p.release], address(8)-3), 3)
        self.assertEqual(read(rows[p.handle], address(8)), 6)
        self.assertEqual(read(rows[p.answer], address(8)), 1)
        self.assertEqual(intervention(8, n, "python"), (0, 1))

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_native(self):
        self.assertEqual(verify(8, range(8)), verify(8, range(8), "python"))
        for g in (0, 6, 8, 14, 15):
            verify(g, range(8))
            self.assertEqual(intervention(g, 0), (1, 0))
            self.assertEqual(intervention(g, 7), (0, 1))

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_deep(self):
        rows = verify(8, range(31, 32))
        self.assertEqual([EDGE-address(8, i) for i in range(6)], [-28, -33, -34, -37, -38, -40])
        p = plan(8, 31)
        self.assertEqual((p.release, p.contact, p.again), (1040912, 1048590, 1059668))
        self.assertEqual(rows[p.launch] & 127, initial(8))
        self.assertEqual(intervention(8, 31), (0, 1))


if __name__ == "__main__":
    unittest.main()
