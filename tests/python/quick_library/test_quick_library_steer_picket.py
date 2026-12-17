from itertools import product
import unittest

from research.quick_library.steer_picket.quick_library_steer_picket import replay, seed


class Picket(unittest.TestCase):
    def test_gate(self):
        for a, b, edit, w in product((0, 1), (0, 1, None), (False, True), ("", "010100011"*31)):
            _, bit, hit = replay(a, b, w, edit)
            self.assertEqual(bit, int(not (a or b)))
            if b is None:
                self.assertEqual(hit, 48 if a ^ edit else None)
            else:
                self.assertEqual(hit is not None, bool(a or b) and not edit)

    def test_raw(self):
        self.assertEqual(replay(0, None, "010", True, "python")[2], 48)
        self.assertEqual(replay(0, 1, "010", False, "python")[2], 36)
        for b in [None, 0, 1]:
            s, t = seed(0, b), seed(1, b)
            self.assertEqual([i for i in range(26) if s[i] != t[i]], [12])
        with self.assertRaises(ValueError):
            seed(2)
