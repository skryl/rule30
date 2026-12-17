"""Unmodified byte timing, with exact all-tick detectors."""
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape.quad_flash.double_tape_quad_flash import OFFSET, PERIOD, detector, job
from research.general.orbits.orbits import EXE


class Local(unittest.TestCase):
    def test_distinct(self):
        patterns = [detector(q) for q in range(4)]
        self.assertEqual(list(map(len, patterns)), [4630, 4631, 4626, 4630])
        self.assertEqual(len({p[:4608] for p in patterns}), 4)


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_labels(self):
        for x, y in ((0, 1), (1, 0), (3, 0), (2, 2)):
            p, r = job(x, y)
            labels = [min(x, 3), 3-max(0, min(x, 3)-y)]
            self.assertEqual([b.after for b in r.x+r.y], labels)
            self.assertEqual(p.events(), [(OFFSET+PERIOD*i, q) for i, q in enumerate(labels)])

    def test_early(self):
        p, r = job(2, 1, size_x=2)
        self.assertEqual(p.events(), [(1612, 2), (10782, 2), (19952, 2)])
        for edit in ((0, 1), (9, 2), (13, 3)):
            a, b = job(2, 1, size_x=2, edit=edit)
            self.assertEqual(a, p)
            events = a.events(flip=b.flip)
            self.assertEqual(events, [(OFFSET+PERIOD*i, z.after) for i, z in enumerate(b.x+b.y)])
            self.assertEqual([t for t, q in events if q == 2], [1612] if edit[0] >= 8 else [])
            self.assertNotEqual(r.word(r.y, "third"), b.word(b.y, "third"))


if __name__ == "__main__":
    unittest.main()
