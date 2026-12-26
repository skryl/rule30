"""Independent enumeration of rigid eight-tick waves and their two receivers."""

from unittest import TestCase, skipUnless

from research.general.complexity import rigid
from research.general.orbits.orbits import EXE


class RigidTest(TestCase):
    def test_graph(self):
        depths, step = rigid.survivors()
        self.assertEqual((len(depths), depths[0], depths[-1]), (34, 65536, 205))
        self.assertTrue(all(a > b for a, b in zip(depths, depths[1:])))
        self.assertEqual(set(step), set(step.values()))
        words = list(rigid.waves())
        self.assertEqual(sorted(map(len, words)), [1, 5, 65, 67, 67])
        phases = {rigid.rotate(w, i) for w in words for i in range(len(w))}
        self.assertEqual(len(phases), 205)
        for n, a in [(1, 0), (5, 7), (65, 0x10182c66ba8ada4bf),
                     (67, 0x552f46a3a9e2150cc), (67, 0x55a571b9acbbd5e16)]:
            self.assertIn(format(a, f"0{n}b")[::-1], phases)
        for w in phases:
            self.assertEqual(rigid.block(int((17*w)[:17][::-1], 2)) & 1,
                             int((10*w)[9]))

    def test_cuts(self):
        entries = sorted(rigid.commands())
        self.assertEqual([op for op, _ in entries], [0, 1, 2, 3, 5, 7, 8, 9])
        self.assertEqual([rigid.protect(op, w) for op, w in entries],
                         [(1, 15), (1, 15), (2, 17), (1, 15),
                          (2, 15), (14, 16), (14, 16), (2, 16)])
        self.assertEqual(dict(entries)[8], rigid.rotate(dict(entries)[2], 3))
        self.assertEqual(sum(1 << v for v in rigid.bright()),
                         0xa222a2222222a222a22222222222a222a222222222222222a22222222222a222)
        with self.assertRaises(ValueError):
            rigid.barrier("0", 0)

    @skipUnless(EXE.is_file(), "build orbit_fast for physical checks")
    def test_replay(self):
        rigid.replay()
