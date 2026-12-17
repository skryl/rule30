import unittest
from itertools import product

from research.bobbin.wheel.bobbin_wheel import (advance, encoded, fourths, initial, labels, observe,
                          overwrite, patch, preset, raw, program, run, size)


class WheelTests(unittest.TestCase):
    def test_dynamic(self):
        v = preset(1, 0, 2)
        rows = list(run(v, 18, 12))
        self.assertEqual([r.index for r in rows], [1, 2, 3]*4)
        self.assertEqual([r.blocks for r in rows[::3]], [27, 30, 33, 36])
        for a, b in zip(rows, rows[1:]):
            self.assertEqual(a.starts[1:], b.starts[:2])
            self.assertEqual(a.blocks+a.populations[0], b.blocks)

    def test_all_small(self):
        for d in range(4):
            for v in product(range(3), repeat=d):
                rows = list(run(v, 6*d, 5))
                self.assertEqual([r.index for r in rows[:3]],
                                 [d-v.count(i) for i in (0, 2, 1)])
                for r in rows:
                    self.assertEqual(r.index, sum(r.populations))

    def test_substitute(self):
        v = preset(0, 1, 1)
        for n in range(12, 15):
            t, page = initial(v, n)
            b = size(page, n, 2)
            for m in range(3):
                first = encoded(m, b)
                nominal = observe(2, n, (t, page), first=first)
                self.assertEqual(nominal.populations, (m, v.count((1-n) % 3)))
                for k in range(5):
                    alt = observe(2, n, (t, page), first=first,
                                  second=encoded(k, b+m+len(labels(2))))
                    self.assertEqual(alt.index, k)
                    self.assertEqual(alt.starts, nominal.starts)

    def test_overwrite(self):
        v = preset(1, 0, 2)
        for k in (0, 1, 2, 20, 27):
            self.assertEqual(list(overwrite(v, 18, k, 12)), [k, 0, 2]*4)

    def test_arbitrary_right_suffix(self):
        v = preset(0, 1, 1)
        t, page = initial(v, 12)
        b = 5*size(page, 12, 2)
        q = page[:b]
        for suffix in ("", "11110"*10, "00010", "0100000100"):
            left, whole = q, q+suffix
            for _ in range(18):
                self.assertTrue(whole.startswith(left))
                self.assertEqual(len(whole) % 5, 0)
                left = advance(t, left, len(left))
                whole = advance(t, whole, len(whole))

    def test_relay_cut(self):
        v = preset(1, 0, 2)
        t, page = initial(v, 18)
        b = 5*size(page, 18, len(v))
        right = page[b:]
        changed = page[:b]+patch(right, fourths(len(right)//5), "1"*(len(right)//5))
        for n in range(18, 33):
            l = 5*size(page, n, len(v))
            self.assertEqual(len(changed) % 5, 0)
            self.assertEqual(changed[:l], page[:l])
            page = advance(t, page, len(page))
            changed = advance(t, changed, len(changed))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            preset(-1, 0, 0)
        with self.assertRaises(ValueError):
            raw(program((3,)))
        with self.assertRaises(ValueError):
            list(run((0,), 4, 1))
        with self.assertRaises(ValueError):
            list(overwrite((1,), 6, 100, 3))


if __name__ == "__main__":
    unittest.main()
