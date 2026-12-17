import unittest

from research.general.branches.branch import INVERSE_EXE
from research.cyclic.scan_horn_siren.cyclic_scan_horn_siren import (
    BOOK, FLAG, POP, REPORT, commands, compiled, replay, source, written,
)
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import ALTERNATE, ARRIVE, advance, expand, packet
from research.general.orbits.orbits import EXE


class HornSiren(unittest.TestCase):
    def test_program(self):
        self.assertEqual(tuple(compiled()),
                         ("1000", FLAG, FLAG, "", "00001000", FLAG, FLAG, "",
                          FLAG, FLAG, FLAG, "", "00001000", FLAG, FLAG, ""))
        self.assertEqual((POP, REPORT), (86009, 50100))
        for p in (0, 1, 5, 24):
            first = 16*p+8
            marked = list(source(p, 1, first+120))
            quiet = list(source(p, 0, first+120))
            self.assertEqual(len(marked[0][0]), len(quiet[0][0]))
            self.assertEqual(marked[0][0][1:], quiet[0][0][1:])
            self.assertEqual(marked[0][1], marked[first][0][:4])
            self.assertEqual(marked[first][1], FLAG)
            self.assertEqual(marked[first+12][0][:4], FLAG)
            self.assertEqual([w for _, w in marked[first+13:first+15]], [FLAG, FLAG])
            for k, (w, _) in enumerate(marked):
                self.assertEqual("11" in w, k > first)
            for k, (w, push) in enumerate(quiet):
                self.assertTrue(w)
                self.assertNotIn("11", w)
                self.assertIn(push, ("", "00001000"))
            for r in range(10):
                j = first+20+4*r
                self.assertEqual(marked[j][0], FLAG*(r+3))
                self.assertEqual(marked[j+4*(r+3)][0], FLAG*(2*(r+3)))

    def test_all_contacts(self):
        for b in (0, 1):
            for p in (0, 1, 3, 11):
                phase = b
                for k, (w, push) in enumerate(source(p, b, 16*p+121)):
                    self.assertEqual(packet(phase)[7] == "0", w[0] == "1")
                    for n, op in enumerate(commands(p, k)):
                        bits = packet(phase)
                        if n == 3:
                            self.assertEqual(written("0000000"+bits[:8]), push)
                            self.assertEqual(bits[5] == "0", bool(push))
                            self.assertEqual(bits[2:6] == FLAG, push == FLAG)
                            self.assertEqual(bits[3:5] == "11", push == FLAG)
                        pre, post, alt = BOOK[op]
                        top = advance(pre, phase)
                        self.assertEqual(len(expand(pre)) == 5 and top == 0,
                                         n == 4 and push == FLAG)
                        phase = advance(post, (ALTERNATE if alt else ARRIVE)[top])

    def test_validation(self):
        for bad in ((-1, 1, 3), (0, 2, 4), (0, 1, 0)):
            with self.assertRaises(ValueError):
                list(source(*bad))
        with self.assertRaises(ValueError):
            replay(0, 1, 12, cut=4)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_unedited_and_single_cut(self):
        marked = replay(0, 1, 9, right="001011")
        self.assertEqual(marked.outputs[::4], ("1000", "00001000", FLAG))
        self.assertEqual(marked.alarms, (738172,))
        quiet = replay(0, 0, 9)
        self.assertEqual(quiet.outputs[::4], ("", "00001000", ""))
        self.assertEqual(quiet.alarms, ())
        changed = replay(0, 1, 9, cut=8, right="001011")
        self.assertEqual(changed.outputs[::4], ("1000", "00001000", ""))
        self.assertEqual(changed.alarms, ())


if __name__ == "__main__":
    unittest.main()
