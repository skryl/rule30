"""First high and earliest influence of a generated pulse, on full initial rows."""

from itertools import product
from unittest import TestCase, main

from research.track.spool import spindle_portal_contact_mask as mask


class ContactMask(TestCase):
    def test_locations(self):
        data = "0100101"
        base = mask.load("0"*len(data), 0)
        alt = mask.load(data, 1)
        diff = [i for i, (x, y) in enumerate(zip(base.data, alt.data), base.start) if x != y]
        self.assertEqual(diff, [-4-2*(996+i) for i in (6, 4, 1)]+[1456])

    def test_first_high(self):
        for word in product("01", repeat=4):
            w = "".join(word)
            x, y = [mask.replay(w, a, 8) for a in range(2)]
            expected = None if "1" not in w else 1992+w.index("1")
            self.assertEqual(x.first, expected)
            self.assertEqual(y.first, expected)
            self.assertEqual(x.observed, y.observed)
            for i, (p, q) in enumerate(zip(x.parallel, y.parallel)):
                self.assertEqual(p != q, "1" not in w[:i])

    def test_large_array(self):
        w = "0"*1300+"101"
        x = mask.replay(w, 0)
        y = mask.replay(w, 1)
        self.assertEqual(x.first, 3292)
        self.assertEqual(y.first, 3292)
        self.assertNotEqual(x.parallel[1300], y.parallel[1300])
        self.assertEqual(x.parallel[1301:], y.parallel[1301:])


if __name__ == "__main__":
    main()
