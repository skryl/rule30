"""Literal comparisons across two unchanged high register writes."""
import unittest

from research.general.lamp_lag import lamp_lag as lag


def successful(x):
    """All one-site comparisons with no physical alarm through tick 23."""
    rows = lag.observe(x, 0, 24, "python")
    assert [t for t, row in enumerate(rows) if lag.alarm(row)] == [23]
    return {k for k in range(1, 5)
            if not any(map(lag.alarm, lag.observe(x, 0, 24, "python", (0, k))))}


class TestLampLag(unittest.TestCase):
    def test_complete_cone(self):
        self.assertEqual(lag.exhaustive(), (90752, 87680, (56000, 27264, 4672, 2816)))

    def test_literal_sites(self):
        for x, site, start in ((3, 1, 32), (19, 2, 16), (127, 3, 8), (115, 4, 16)):
            p = lag.replay(x, 0, "python")
            self.assertEqual((p.site, p.start), (site, start))
            self.assertEqual((p.alarm_tick, p.real_start, p.alternate_start),
                             (start+31, start+41, start+33))
            self.assertEqual(p.earlier, start+(1 if site == 2 else 7))
            self.assertEqual((p.old, p.written), ("1", "0") if site == 4 else ("0", "1"))

    def test_late(self):
        for x in (0, 3, 19, (1 << 85) + 63):
            for earliest in (1, 17, 127, 2050):
                p = lag.replay(x, earliest, "python")
                self.assertLessEqual(earliest, p.start)
                self.assertLess(p.start, earliest+1408)
                self.assertNotEqual(p.old, p.written)

    def test_tree(self):
        taps, depths = set(), set()
        for x in range(3, 8192, 4):
            site, path = lag.select(lambda k: x >> (k-1) & 1)
            self.assertIn(site, (1, 2, 3, 4))
            taps.update(path)
            depths.add(len(path))
        self.assertEqual((taps, max(depths)), (set(range(3, 14)), 7))

    def test_site_lower_bound(self):
        for k, x in enumerate((2531, 63, 303, 3875), 1):
            self.assertEqual(successful(x), {k})
        for k, x in enumerate((2231, 4047, 1219, 575, 355, 227, 227), 4):
            self.assertFalse(successful(x) & successful(x ^ (1 << (k-1))))
        outer = (3, 11, 12, 13, 14)
        roots = iter((1251, 2403, 3939, 3939, 1891, 227, 3939, 3939, 3939, 227))
        for i, k in enumerate(outer):
            for j in outer[i+1:]:
                x = next(roots)
                self.assertFalse(successful(x) & successful(x ^ (1 << (k-1))) &
                                 successful(x ^ (1 << (j-1))))

    def test_stale_bound(self):
        p = lag.replay(1072, 0, "python")
        self.assertEqual((p.site, p.earlier, p.start), (2, 1, 0))
        rows = lag.observe(1072, 0, 9, "python")
        self.assertEqual("".join(row[8] for row in rows[1:]), "01111111")
        self.assertEqual(successful(272735), {2})

    def test_input_domain(self):
        for word, tick in ((-1, 0), (2, 0), (3, -1)):
            with self.assertRaises(ValueError):
                lag.replay(word, tick, "python")


if __name__ == "__main__":
    unittest.main()
