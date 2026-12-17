"""Finite checks for the common substitution cycle and actual binary Bobbin tape."""
from unittest import TestCase

from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import compare, tree
from research.forward_loom.runnel.forward_loom_runnel import (ANCHOR, PHASE, T, chunks, commands, move, packet,
                                 reference, trace, width)


class RunnelTest(TestCase):
    def test_eight_cycle(self):
        for q, i in enumerate(PHASE):
            p = packet(i)
            self.assertEqual(4*int(p[6])+2*int(p[4])+int(p[7]), q)
            self.assertEqual(move(i, "3")[-1], PHASE[(q+1) % 8])
            self.assertEqual(move(i, "0")[-1], PHASE[(q+4) % 8])

    def test_substitution_from_all_phases(self):
        for i in range(9):
            w = "3"
            for _ in range(4):
                w = w.replace("3", "333033")
                j = i
                for key in w:
                    j = move(j, key)[-1]
                self.assertEqual(j, move(i, "3")[-1])
            self.assertEqual(i, move(i, "idle")[-1])

    def test_raw_panel(self):
        for d in range(5):
            for n in range(3):
                raw = tree(n+d)
                groups = chunks(d, raw)
                self.assertEqual("".join(groups), raw)
                self.assertEqual("".join(w[0] for w in groups), tree(n))
                self.assertTrue(all(len(w) == (width(d) if w[0] == "3" else 1)
                                    for w in groups))

    def test_commands(self):
        d = 1
        a, b = chunks(d, tree(d)), chunks(d, tree(d+2))
        n = 4
        aa = tuple(commands(d, a, a, n))
        ab = tuple(commands(d, a, b, n))
        bb = tuple(commands(d, b, b, n))
        for k in range(n):
            self.assertEqual(aa[14*k:14*k+7], ab[14*k:14*k+7])
            self.assertEqual(bb[14*k+7:14*k+14], ab[14*k+7:14*k+14])
        self.assertEqual(ab[-2:], ("release", "probe"))
        self.assertEqual(trace(d, a, b, n).writes, ((3, 3),)*3+((3, 0),))

    def test_literal_bobbin(self):
        for d in range(4):
            for i in (0, 1):
                for j in (0, 1):
                    rec = reference(d, i, j)
                    self.assertEqual(rec.alarm is not None, compare(2*i+d, 2*j+d))
                    if i == j:
                        self.assertEqual(rec.alarm,
                                         T*((2*width(d)+2)*len(tree(2*i))+1)+ANCHOR)
                        for r, (a, b) in enumerate(rec.layers):
                            self.assertEqual(a, b)
                            self.assertEqual(a, tuple(map(int, tree(2*i+d-r))))
                    else:
                        self.assertIsNone(rec.alarm)
                        self.assertNotEqual(*rec.writes[-1])
                        self.assertEqual(len(rec.writes), 4)

    def test_causes(self):
        for d in range(1, 5):
            rec = reference(d, 0, 0)
            for r in range(d):
                self.assertEqual(rec.layers[r][0][4], 3)
                veto = reference(d, 0, 0, r)
                self.assertEqual(veto.edit, T*(4*width(r)+1))
                self.assertEqual(veto.writes, ((0, 3),))
                self.assertIsNone(veto.alarm)

    def test_malformed_inputs(self):
        self.assertRaises(ValueError, chunks, 1, "3")
        self.assertRaises(ValueError, chunks, 1, "F")
        self.assertRaises(ValueError, reference, 1, -1, 0)
        self.assertRaises(ValueError, reference, 1, 0, 0, 1)
        self.assertRaises(ValueError, reference, 1, 0, 1, 0)
