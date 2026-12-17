from itertools import product
from unittest import TestCase

from research.queue_veto.parity.queue_veto_parity import install, source, survey


class Parity(TestCase):
    def test_placement(self):
        self.assertEqual(install(""), install("0"))
        self.assertEqual(install("0"), ("00011001", 8, 819, 257, 4294966477))
        self.assertEqual(install("1"), ("00110001", 8, 795, 769, 4294966501))
        self.assertEqual(install("10")[3], 1+7*(1 << 14))
        self.assertEqual(source(""), 2355405)
        self.assertEqual(source("1"), 6672613)

    def test_source(self):
        for n in range(8):
            labels = ("".join(p) for p in product("01", repeat=n))
            for v in labels:
                cells, j, e, q, date = install(v)
                self.assertEqual(len(cells), 8+6*max(n-1, 0))
                self.assertEqual(j, len(cells)+v[1:].count("1"))
                self.assertEqual(e+date, 1 << (32+16*max(n-1, 0)))
                self.assertEqual(q % 4, 1)
                self.assertNotEqual(q % 13, 0)
                self.assertLess(source(v), date)
        self.assertGreater(source("1101"*27), 2**1000)

    def test_windows(self):
        rows = survey(1)
        self.assertEqual(rows["00"][:3], (14, -33, 35348556605))
        self.assertEqual(rows["01"][:3], (15, -35, 74486198061))
        self.assertEqual(rows["10"][:3], (14, -33, 243679832989))
        self.assertEqual(rows["11"][:3], (15, -35, 217020968845))
        self.assertEqual(set(rows), {"00", "01", "10", "11"})
        for key, row in rows.items():
            self.assertEqual(row[5:7], (None, None) if key.count("1") % 2 else (330, 331))
        short = survey(0)
        other = survey(0, "python")
        for key, row in short.items():
            self.assertEqual(row[:-1], other[key][:-1])

    def test_domain(self):
        with self.assertRaises(ValueError):
            source("102")
        with self.assertRaises(ValueError):
            survey(-1)
