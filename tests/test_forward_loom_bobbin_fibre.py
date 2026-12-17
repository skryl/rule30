from itertools import product
from unittest import TestCase

from research.forward_loom_bobbin.fibre.forward_loom_bobbin_fibre import apply, check, example


class FibreTest(TestCase):
    def test_front(self):
        cases, leads = check()
        self.assertEqual(cases, 50)
        self.assertEqual(len(leads), 19)
        self.assertEqual(max(len(w) for _, w in leads), 2)

    def test_fibonacci(self):
        for n in range(5):
            for w in product("01", repeat=n):
                for twice in (False, True):
                    rows = example("".join(w), twice)
                    self.assertEqual([s.write for _, _, s in rows[2:]],
                                     [3, 4, 3, 4, 3] if twice else [3, 4, 3])

    def test_no_copy(self):
        for n in range(5):
            for w in product(range(5), repeat=n):
                for p in product(range(5), repeat=2):
                    q, y = apply(p, w)
                    if q in ((3, 4), (4, 3)) and q != p:
                        self.assertFalse(any(y[j:j+n] == w for j in range(len(y)-n+1)))

    def test_bad(self):
        self.assertRaises(ValueError, example, "2")
