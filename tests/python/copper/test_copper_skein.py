from itertools import product
from unittest import TestCase

from research.copper.skein.copper_skein import field, replay, source


class TestSkein(TestCase):
    def test_generated(self):
        for prefix, ab, suffix in product(("","0","10","111"), ("00","01","10","11"), ("","1","01")):
            a, b = ab
            l = prefix+a+suffix
            r = prefix+b+suffix
            rank, x, y = source(l, r, len(prefix))
            self.assertEqual(rank % 5, 3)
            self.assertEqual(x, (a, "0" if a == "1" else ""))
            self.assertEqual(y, ("1", "00110") if ab == "01" else ("0", ""))

    def test_edit(self):
        for a, b, edit in product("01", "01", (False, True)):
            v = replay(a, b, edit=edit)
            changed = str(int(a) ^ edit)
            self.assertEqual(v.rank, 233)
            self.assertEqual(v.before, changed)
            self.assertEqual(v.after, str(int(changed+b == "01")))
            self.assertEqual(v.agreement, str(int(changed == b)))

    def test_layout(self):
        rows = [field(a, b).data for a, b in product("01", repeat=2)]
        delta = [{i for i, (a, b) in enumerate(zip(rows[0], word)) if a != b}
                 for word in rows[1:]]
        self.assertTrue(delta[0])
        self.assertTrue(delta[1])
        self.assertFalse(delta[0] & delta[1])
        self.assertEqual(delta[0] | delta[1], delta[2])

    def test_bounds(self):
        with self.assertRaises(ValueError):
            replay("00", "10", 1)
        with self.assertRaises(ValueError):
            replay("1", "1", 1)
