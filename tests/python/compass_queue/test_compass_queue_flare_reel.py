import unittest
from itertools import product

from research.compass_queue.flare_reel.compass_queue_flare_reel import due, install, replay, slot, source, written


def vectors(n):
    return ("".join(x) for x in product("01", repeat=n))


class ReelTests(unittest.TestCase):
    def test_independent(self):
        for n in range(1, 5):
            rows = {v: install(source(v)) for v in vectors(n)}
            base = rows["0"*n]
            for v, row in rows.items():
                self.assertEqual((base.left, base.start, base.right),
                                 (row.left, row.start, row.right))
                changed = [26+i for i, (a, b) in enumerate(zip(base.data, row.data)) if a != b]
                self.assertEqual(changed, [slot(n, i) for i, b in enumerate(v) if b == "1"])

    def test_raw(self):
        for n in range(1, 4):
            for v in vectors(n):
                for after in (None, 0):
                    a = replay(v, after=after)
                    ref = replay(v, after=after, backend="python")
                    self.assertEqual(a.clock, ref.clock)
                    self.assertEqual(a.contacts, ref.contacts)
                    self.assertEqual(a.first, None if "1" in v else due(n))
                    self.assertEqual(a.contacts[2*n].tape, written(v))
                    self.assertEqual(a.contacts[4*n].tape, "01"*v.count("1"))

    def test_suffix(self):
        n = 3
        for v in vectors(n):
            base = replay("0"*n)
            target = replay(v)
            for d in range(n):
                if "1" in v[:d]:
                    break
                r = replay(v, after=d)
                k = 2*(n+d)
                self.assertEqual(r.contacts[:k], base.contacts[:k])
                self.assertEqual(r.contacts[k:], target.contacts[k:])
                self.assertEqual(r.first, target.first)

    def test_late(self):
        for v in ("00000", "00011", "01101"):
            r = replay(v, after=1)
            self.assertEqual(r.contacts[12].tape, written(v[1:]))
            self.assertEqual(r.contacts[20].tape, "01"*v.count("1"))

    def test_invalid(self):
        for word in ("", "10x", "00", "1011", "1"):
            with self.assertRaises(ValueError):
                install(word)
        for v, d in (("10", 1), ("00", 2), ("1", -1)):
            with self.assertRaises(ValueError):
                replay(v, after=d)
