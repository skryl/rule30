import unittest

from research.general.branches.branch import INVERSE_EXE
from research.drum.pitch_logic_intake_forest.drum_pitch_logic_intake_forest import OUTLETS, generations, install, replay
from research.general.orbits.orbits import EXE


class ForestTests(unittest.TestCase):
    def test_grouping_and_rank(self):
        self.assertEqual(generations(4, 1), ((0, 2, 4), (6, 9, 12, 24, 27, 30, 42, 45, 48)))
        for offset in (4, 5, 9, 107):
            layers = generations(offset, 6)
            marks = [i for layer in layers for i in layer]
            for n, layer in enumerate(layers):
                self.assertEqual(len(set(layer)), 3*3**n)
            self.assertTrue(all(j+2 <= i for j, i in zip(marks, marks[1:])))
            for n in range(sum(map(len, layers[:-1]))):
                self.assertEqual(marks[3*n+3:3*n+6], [offset+9*marks[n]+k for k in OUTLETS])

    def test_shared_background(self):
        base, control = install(0, depth=0)
        for u in range(4):
            y, seq = install(u, depth=0)
            self.assertEqual((y.start, seq), (base.start, control))
            self.assertEqual([y.start+i for i, v in enumerate(zip(y.data, base.data)) if v[0] != v[1]],
                             [i for i, b in zip((15, 54), divmod(u, 2)) if b])

    def test_all_roots(self):
        for u in range(4):
            a, c = divmod(u, 2)
            _, h = replay(u, depth=0, right="1101")
            self.assertEqual([s.front for s in h], [c, 0, a, 0, a ^ c])
            self.assertEqual([h[j].rear for j in (0, 2, 4)], [a, a ^ c, c])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_three_overlapping_trees(self):
        for u in range(4):
            a, c = divmod(u, 2)
            _, h = replay(u)
            for j, bit in zip((0, 2, 4), (c, a, a ^ c)):
                children = [h[4+9*j+k] for k in OUTLETS]
                self.assertEqual([v.front for v in children], [bit]*3)
                self.assertEqual([v.rear for v in children], [h[j].rear, h[j].rear ^ bit, h[j].rear])
                self.assertTrue(all(v.data == ("00"+str(bit))*3 for v in children))
            for s, t in zip(h, h[1:]):
                self.assertEqual(t.rear, s.rear ^ s.front)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_each_child_has_a_writable_source(self):
        for j, k in zip((0, 2, 4), OUTLETS):
            for v in (0, 1):
                u = 0 if v else 1 if j != 2 else 2
                _, h = replay(u, write=(j, k, v))
                child = h[4+9*j+k]
                self.assertEqual(int(h[j].data[k]), 1-v)
                self.assertEqual(child.front, v)
                self.assertEqual(child.data[2::3], str(v)*3)
                self.assertEqual(child.rear, h[j].rear ^ (v if k == 5 else 0))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_independent_scalar(self):
        self.assertEqual(replay(2, depth=0)[1], replay(2, depth=0, backend="scalar", right="101")[1])

    def test_invalid(self):
        for p, n in ((4, -1), (3, 1)):
            with self.assertRaises(ValueError):
                generations(p, n)
        with self.assertRaises(ValueError):
            replay(4)
        for w in ((0, 1, 1), (0, 8, 1), (0, 5, 2)):
            with self.assertRaises(ValueError):
                replay(0, depth=0, write=w)


if __name__ == "__main__":
    unittest.main()
