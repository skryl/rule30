"""An alarm on every byte, with and without a single physical intervention."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape.quad_gate.double_tape_quad_gate import SPAN, WIDTH, detector, guard, job
from research.general.orbits.orbits import EXE


class Local(unittest.TestCase):
    def test_restoration(self):
        for query in (0, 1, 2, 3, None):
            f = guard(query)
            self.assertEqual(len(f), 9)
            for q in range(4):
                self.assertEqual(f[0][q] == 0 and f[1] == tuple(range(4)), query == q)
                s = q
                for step in f:
                    s = step[s]
                self.assertEqual(q, s)

    def test_controls(self):
        for bad in (-1, 4, False):
            with self.assertRaises(ValueError):
                guard(bad)
        for bad in (dict(probes=(0, 1)), dict(state=4), dict(edit=(8, 1))):
            with self.assertRaises(ValueError):
                job(2, 1, **bad)


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_causal(self):
        self.assertEqual(len(detector()), WIDTH)
        part, ordinary = job(2, 1, size_x=2, full=False)
        self.assertEqual([r.after for r in ordinary.x + ordinary.y], [2, 2, 2])
        self.assertEqual(part.hits(), [SPAN*i + 3330 for i in (1, 2, 3)])
        alt, edited = job(2, 1, size_x=2, edit=(13, 3), full=False)
        self.assertEqual(alt, part)
        self.assertEqual(edited.flip, (69907, -365))
        self.assertEqual(edited.word(edited.y, "opened"), 1)
        self.assertNotEqual(edited.word(edited.y, "third"), ordinary.word(ordinary.y, "third"))
        self.assertEqual(alt.hits(flip=edited.flip), [42470])
        with self.assertRaises(ValueError):
            part.hits(part.erase)

    def test_selective(self):
        p, r = job(1, 0, probes=(3, None, 2), full=False)
        self.assertEqual([b.after for b in r.x + r.y], [1, 2])
        self.assertEqual(p.hits(), [3330, 81610])
        q, a = job(1, 0, state=0, probes=p.probes, full=False)
        self.assertEqual([b.after for b in a.x + a.y], [3, 0])
        self.assertEqual(p.row.start, q.row.start)
        self.assertEqual([p.row.start+i for i, (x, y) in enumerate(zip(p.row.data, q.row.data))
                          if x != y], [-2])
        self.assertEqual(q.hits(), [])


if __name__ == "__main__":
    unittest.main()
