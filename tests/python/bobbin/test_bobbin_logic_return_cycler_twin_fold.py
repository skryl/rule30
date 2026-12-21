from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_fold import (
    ROOT, STAIR, block, constraints, core, folded, head, reduce_front, six, take,
)


class TestTwinFold(unittest.TestCase):
    def test_canonical(self):
        self.assertEqual(core(False, 4, "43000"), (4, "34"))
        self.assertEqual(core(True, 4, "20241302413"), (4, "2"))
        for n in range(101):
            w = ("02413"*21)[105-n:]
            self.assertEqual(core(True, 4, w), ((4-2*n) % 5, ""))
            self.assertEqual(reduce_front(w), ("02413"*5)[25-n%25:])

    def test_active_stair(self):
        for signal, r in product((False, True), range(3)):
            p, q = head(signal, r)
            self.assertEqual((len(p), len(q)), (196, 196))
            self.assertEqual(block(q, STAIR), (q, "0"*625))
            self.assertEqual(block(p, ROOT)[1], ROOT)

    def test_passive_stair(self):
        for s in range(2):
            p, q = take(s)
            self.assertEqual((len(p), len(q)), (47, 47))
            self.assertEqual(block(q, "0"), (q, "303"))
            self.assertEqual(block(q+"4", "0"*25), (q+"4", STAIR))

    def test_suffix_reduction(self):
        for f, signal in product(("", ROOT, ROOT+"241", "223123120"), (False, True)):
            self.assertEqual(reduce_front(f+STAIR*3), reduce_front(f))
            for r, s in product(range(3), range(2)):
                self.assertEqual(folded(f+STAIR, signal, r, s), folded(f, signal, r, s))
        self.assertFalse(six(ROOT))

    def test_two_pairs(self):
        names = []
        for line in constraints():
            name, a, b, c, d = line.split()
            names.append(name)
            self.assertEqual(a[0]+b[0]+c[0]+d[0], "0000")
            self.assertEqual({len(v) for v in (a, b, c, d)}, {197 if name == "stopped" else 48})
        self.assertEqual(names, ["stopped", "take"])
