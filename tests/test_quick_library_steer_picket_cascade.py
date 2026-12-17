from itertools import product
import unittest

from research.quick_library.steer_picket_cascade.quick_library_steer_picket_cascade import replay, seed


class Cascade(unittest.TestCase):
    def test_all_branches(self):
        for a, b, edit, w in product((0, 1), (0, 1, None), (False, True), ("", "0011011"*61)):
            visit = (8 if b is None else 9) if edit else None
            _, first, mid, hit = replay(a, b, w, flip_visit=visit)
            accepted = not a and (b is None or bool(b))
            self.assertEqual(hit is not None, accepted != edit)
            self.assertEqual(mid, int(not accepted))
            self.assertEqual(first, a if b is None else int(not (a or b)))

    def test_quiet_waits(self):
        for a, b in [(0, 0), (1, 0), (1, 1)]:
            for n in (10, 11, 100, 1001):
                self.assertEqual(replay(a, b, flip_visit=n)[-1],
                                 4*n+(32 if n % 2 != a else 48))
        with self.assertRaises(ValueError):
            replay(0, 1, flip_visit=10)

    def test_twin(self):
        self.assertEqual([i for i in range(26) if seed(0)[i] != seed(1)[i]], [16])
        self.assertEqual(replay(0, backend="python")[-1], 76)
        self.assertEqual(replay(1, flip_visit=8, backend="python")[-1], 64)
