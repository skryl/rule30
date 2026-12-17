import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape.geometric.double_tape_geometric import ENDPOINT, RIGHT_UNIT
from research.general.orbits.orbits import cone
from research.general.recurrent.recurrent import _evolve
from research.two.five_zero.two_five_zero import program, replay, source


class ZeroWireTest(unittest.TestCase):
    def test_extreme_cone(self):
        # Only the mark position varies. The independent unmarked upper
        # stock determines all rays below the receiver at its input tick.
        arm = source()
        raw = int(cone(arm, 160, 184+2*5919+8)[::-1], 2)
        reference = _evolve(raw, 5919)
        for n in (0, 1):
            j = ENDPOINT+RIGHT_UNIT*n
            self.assertEqual(arm[j], 1)
            x = raw & ~(1 << (j-160))
            y = _evolve(x, 5911)
            self.assertEqual((y >> 40) & 1, n == 0)
            for edit in (0, 1):
                z = y ^ (edit << 40)
                q = _evolve(z, 8)
                self.assertEqual((q ^ reference) & (2**24-1), 0)
                self.assertEqual(q >> 24 & 1, n ^ edit)
                out = _evolve(q, 3) >> 24 & 3
                self.assertEqual((out >> 1)+2*(out & 1), 2-(n ^ edit))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast to replay the large inverse")
    def test_uninterrupted_cone(self):
        p = program()
        self.assertEqual((p.ray, p.wire, p.date), (7380, 13307, 34727))
        x, y = p.board(0), p.board(1)
        self.assertEqual(x.start, y.start)
        self.assertEqual((x[p.mark(0)], y[p.mark(0)]), (0, 1))
        self.assertEqual((x[p.mark(1)], y[p.mark(1)]), (1, 0))
        for n in (0, 1):
            for edit in (False, True):
                trace = replay(p, n, edit=edit)
                self.assertEqual(trace.wire, 1-n)
                bit = n ^ edit
                self.assertEqual(trace.received, bit)
                self.assertEqual((trace.opened, trace.closed), (1, 2-bit))
                self.assertEqual(trace.states, (4*bit,))
                self.assertEqual(trace.hits, () if bit else (p.date,))


if __name__ == "__main__":
    unittest.main()
