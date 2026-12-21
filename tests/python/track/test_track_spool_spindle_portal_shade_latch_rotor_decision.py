from itertools import product
from unittest import TestCase

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade_latch_rotor import WORDS, replay as frames
from research.track.spool.spindle_portal_shade_latch_rotor_decision import PARTS, bare, compile_all, replay, rom


class DecisionTest(TestCase):
    def test_compiler(self):
        table = compile_all()
        self.assertEqual(len(table), 256)
        rows = tuple(rom())
        for m, e in enumerate(table):
            self.assertEqual(e.mask, m)
            self.assertEqual(e.packed, (rows[m//16] >> (17*(m % 16))) & 0x1ffff)
            self.assertEqual(e.path.count("P"), 2)
            self.assertEqual(e.path.count("A")*3+120+PARTS[e.part].width+2, 159)
            self.assertEqual(e.path.count("A")*2+82+len(PARTS[e.part].trace)+1, 112)

    def test_all_physical_cases(self):
        # One disjoint 225-cell dependency cone per (mask, input) pair.
        cones = []
        probes = []
        want = []
        for mask, q in product(range(256), range(8)):
            y = bare(q, mask)
            self.assertEqual(len(y.data), 170)
            probes.append((112, 112+y.start-225*len(cones), 1))
            cones.append(y.data+"0"*55)
            want.append(str((mask >> q) & 1))
        bits = "".join(reversed(cones))
        row = Row(bits, 56-len(bits), "0", "0")
        self.assertEqual(sample(row, probes)[1], want)

    def test_generated(self):
        code = "APAA"
        for data, flag in product(("", "0", "1", "11", "01111"), (0, 1)):
            expected = frames(data, flag, code)[2]
            q = WORDS.index(int(expected[-1], 2))
            for mask in (0, 255, 1 << q, 255 ^ (1 << q), 0x69, 0x0f):
                _, words, bit = replay(data, flag, code, mask)
                self.assertEqual(words, expected)
                self.assertEqual(bit, (mask >> q) & 1)

    def test_invalid(self):
        for q, m in [(-1, 0), (8, 0), (1, -1), (0, 256)]:
            with self.assertRaises(ValueError):
                bare(q, m)
