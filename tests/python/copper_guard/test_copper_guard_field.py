from itertools import product
from unittest import TestCase

from research.copper_guard.field.copper_guard_field import records, replay


class TestGuardField(TestCase):
    def test_independent_words(self):
        for m, n in product(range(3), repeat=2):
            inputs = ["".join(w) for w in product("01", repeat=m+n)]
            results = [replay(w[:m], w[m:]) for w in inputs]
            self.assertEqual(len({r.contact for r in results}), 1)
            self.assertEqual(len({r.rank for r in results}), 1)
            self.assertEqual(len({r.launch for r in results}), 1 << (m+n))
            self.assertEqual(len({r.begins for r in results}), n+1)
            self.assertEqual(len({r.stop for r in results if r.stop}), n+1)
            for w, r in zip(inputs, results):
                self.assertEqual(r.head == "1", "1" in w[:m])
                self.assertEqual(r.stop is None, "1" in w[:m])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            records("0", "x", 0, 1)
        with self.assertRaises(ValueError):
            records("01", "10", 1, 1)
