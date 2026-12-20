import unittest

from research.general.grid_revisit import grid_revisit_visit_quad_meet as meet
from research.general.orbits.orbits import EXE, sample


class MeetTest(unittest.TestCase):
    def test_common_exteriors(self):
        a = meet.install(2, 3)
        b = meet.install(17, 0)
        self.assertEqual((len(a.left), len(a.right)), (152, 20))
        self.assertEqual((a.left, a.right), (b.left, b.right))
        self.assertEqual((a.start-b.start) % 152, 0)
        self.assertTrue(all(a[i] == b[i] for i in range(1, 100)))
        n = min(a.start, b.start)
        self.assertTrue(all(a[i] == b[i] for i in range(n-500, n)))

    def test_counts_and_gate(self):
        pairs = [(0, 0), (1, 0), (2, 1), (8, 2), (9, 1), (10, 5)]
        if EXE.is_file():
            pairs.extend(((18, 20), (51, 6)))
        for h, j in pairs:
            for flip in (None, h//2) if j else (None,):
                name, contacts, outer = meet.replay(h, j, flip_at=flip, beyond=4)
                if EXE.is_file():
                    self.assertNotEqual(name, "python")
                self.assertEqual(outer, list(range(j, j+h+5)))
                for k, c in enumerate(contacts):
                    b = (j+k+int(flip is not None and k >= flip)) % 2
                    self.assertEqual(c, meet.Contact(k, h-k, j+k, int(k < h), b, b*int(k < h)))
                self.assertEqual(len(contacts), h+1)

    def test_generated_contact_pin(self):
        for h, j, k in ((1, 1, 0), (1, 0, 1), (3, 0, 1), (3, 1, 3)):
            row = meet.install(h, j)
            t = 96*k+39
            site = t-meet.width(h)-28
            windows = [(t, site, 1), (t+1, site-1, 1)]
            _, raw = sample(row, windows)
            _, changed = sample(row, windows, flip=(t, site))
            self.assertEqual(raw, [str(int(k < h)), str(int(k < h)*((j+k) % 2))])
            self.assertEqual(changed, [raw[0], str(int(k == h)*((j+k) % 2))])

    def test_reference(self):
        name, contacts, outer = meet.replay(2, 1, flip_at=1, beyond=2, backend="python")
        self.assertEqual(name, "python")
        self.assertEqual((contacts, outer), meet.replay(2, 1, flip_at=1, beyond=2)[1:])

    def test_invalid(self):
        for h, j, flip in ((-1, 3, None), (2, -1, None), (2, 0, 0), (2, 1, -1), (2, 1, 3)):
            with self.assertRaises(ValueError):
                meet.replay(h, j, flip_at=flip)
        with self.assertRaises(ValueError):
            meet.replay(1, 2, beyond=-1)


if __name__ == "__main__":
    unittest.main()
