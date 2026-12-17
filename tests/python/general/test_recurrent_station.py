import unittest

from research.general.recurrent_range import recurrent_range as rr
from research.general.recurrent_station import recurrent_station as st


class RecurrentStationTests(unittest.TestCase):
    def test_fixed_sites(self):
        row = rr.start(0, 1)
        for site in (-273, -1, 0, 20, rr.DATA):
            raw = list(st.sample(row, site, 0, 120))
            expected = [line[0]+2*line[1] for line in row.cone(site, site+1, 120)]
            self.assertEqual(raw, expected)
            self.assertEqual(raw[37:], list(st.sample(row, site, 37, 120)))

    def test_recover(self):
        # Each input pair plus the next output recovers one more cell to the west.
        row = rr.start(0, 1)
        pairs = list(st.sample(row, 0, 0, 310))
        for d in range(1, 311):
            pairs = [(a & 1)*2 + ((b & 1) ^ bool(a)) for a, b in zip(pairs, pairs[1:])]
            self.assertEqual(pairs[0] & 1, row[-d])

    def test_border(self):
        row = rr.start(0, 1)
        self.assertNotEqual(row[-272], row[-12510])
        for i in range(-2000, -272):
            self.assertEqual(row[i], row[i-12238])

    def test_control(self):
        self.assertEqual(st.window(rr.MODE, 0, 159), (33072, 33109))
        self.assertEqual(st.compare(0, rr.MODE, 159), (33072, "00", "11"))
        self.assertEqual(st.window(rr.DATA, 0, 225), (46800, 46842))
        self.assertEqual(st.compare(0, rr.DATA, 225), (46802, "10", "00"))
        self.assertEqual(st.compare(21600, rr.DATA, 1), (209, "01", "00"))

    def test_spatial_event(self):
        for s in range(-3, 4):
            w = list(st.sample(rr.start(0, 1), s, 0, 300))
            self.assertIn(3, w)
            for a, b in zip(w, w[1:]):
                if a & 2 and not b & 2:
                    self.assertEqual(a, 3)

    def test_bad_requests(self):
        with self.assertRaises(ValueError):
            list(st.sample(rr.start(0, 0), 0, 100, 99))
        for args in ((rr.MODE, 30000, 1), (rr.DATA, 0, 1), (5, 0, 300)):
            with self.assertRaises(ValueError):
                st.window(*args)
