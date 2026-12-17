import itertools
import os
import unittest

from research.bobbin.lace.bobbin_lace import verify
from research.collision.cutoff.collision_cutoff import PACKETS, board, due, group, origin, replay
from research.general.weighted.weighted import reference


class CutoffTest(unittest.TestCase):
    def test_four_groups(self):
        for a, b in itertools.product("01", repeat=2):
            text = group(a, b)
            self.assertEqual(reference(text), (1, -3+5*(a != b)))
            self.assertEqual(sum(len(PACKETS[c]) for c in text), 3586)
            self.assertEqual(verify(a, b) is not None, a == b)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            board("01", "0")
        with self.assertRaises(ValueError):
            board("02", "01")

    def test_empty(self):
        self.assertEqual(replay("", "", "python").hits, (192,))

    @unittest.skipUnless(os.getenv("COLLISION_CUTOFF_FULL"), "native raw trajectory tests")
    def test_independent_slots(self):
        n = 4
        words = ["0"*n, "0"*n]
        initial = board(*words)
        for p, k in itertools.product(range(2), range(n)):
            words[p] = "0"*k+"1"+"0"*(n-k-1)
            changed = board(*words)
            words[p] = "0"*n
            self.assertEqual((initial.start, initial.left, initial.right),
                             (changed.start, changed.left, changed.right))
            j = origin(n, k)
            differences = {initial.start+i for i, (a, b) in enumerate(
                zip(initial.data, changed.data, strict=True)) if a != b}
            self.assertEqual(len(differences), (72, 112)[p])
            self.assertIn(j-(578, 870)[p], differences)
            self.assertTrue(differences <= set(range(j-652*(p+1), j-652 if p else j-326)))

    @unittest.skipUnless(os.getenv("COLLISION_CUTOFF_FULL"), "native raw trajectory tests")
    def test_raw(self):
        for n in range(3):
            for bits in itertools.product("01", repeat=2*n):
                u, v = "".join(bits[:n]), "".join(bits[n:])
                report = replay(u, v)
                self.assertEqual(report.hits, (due(2340*n),) if verify(u, v) is not None else ())
                self.assertEqual(report.width, 62554*n+907)
        self.assertEqual(replay("1011", "1011").hits, (54480,))
        self.assertEqual(replay("1011", "1101").hits, ())


if __name__ == "__main__":
    unittest.main()
