import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom_braid.scan.forward_loom_braid_scan import rule110
from research.forward_loom.treadle.forward_loom_treadle import BLOCK, commands, replay, trace
from research.general.orbits.orbits import EXE


def update(bits):
    return "".join(str(rule110(*map(int, bits[k:k+3]))) for k in range(len(bits)-2))


class TreadleTests(unittest.TestCase):
    def test_two_layers(self):
        for n in range(1, 9):
            for bits in map("".join, product("01", repeat=n)):
                u = update(bits)
                h = update(u)
                t = trace(bits)
                self.assertEqual(t.first, u)
                self.assertEqual(t.second, h)
                self.assertEqual(tuple(k//BLOCK for k in t.alarm),
                                 tuple(j+4 for j, b in enumerate(h) if b == "1"))
                self.assertEqual(len(t.phases), 29*n+1)

    def test_blocks(self):
        for e in "01":
            fresh = tuple(commands(e, warm=True))
            quiet = tuple(commands(e))
            self.assertEqual(len(fresh), 29)
            self.assertEqual(fresh[15:19], (5,)*4)
            self.assertEqual(quiet, fresh[:15]+(0,)*4+fresh[19:])
            for pre in map("".join, product("01", repeat=4)):
                self.assertEqual(tuple(commands(pre+e))[-29:], fresh)

    def test_alternating(self):
        for n in (1, 2, 47):
            bits = "01"*n
            p = trace(bits, warm=True)
            q = trace(bits, warm=True, lower=True)
            self.assertEqual(p.first, "1"*(len(bits)+2))
            self.assertEqual(q.first, "0"+p.first[1:])
            self.assertFalse(p.alarm)
            self.assertEqual(q.alarm, (197544,))
            self.assertEqual(q.phases[29:], p.phases[29:])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "needs native replay")
    def test_cell_edit(self):
        p = replay("0", warm=True)
        q = replay("0", warm=True, lower=True)
        self.assertEqual((p.result.first, p.result.second, p.result.alarm), ("111", "0", ()))
        self.assertEqual((q.result.first, q.result.second, q.result.alarm),
                         ("011", "1", (197544,)))
        self.assertEqual(p.result.phases[-1], q.result.phases[-1])
        self.assertEqual(p.column[198030], "1")
        self.assertEqual(q.column[198030], "0")
        self.assertEqual(p.column[:198030]+p.column[198031:], q.column[:198030]+q.column[198031:])

    def test_bad_input(self):
        for bits in ("", "2"):
            with self.assertRaises(ValueError):
                replay(bits)
        with self.assertRaises(ValueError):
            replay("0", lower=True)


if __name__ == "__main__":
    unittest.main()
