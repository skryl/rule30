import unittest

from research.bobbin.relay import bobbin_relay_rail_twenty_three_switch as sw


class ClockSwitch(unittest.TestCase):
    def test_gap_geometry(self):
        base = sw.watch.board("010")
        for k in (0, 5, 13, 81):
            j = sw.position(k)
            n = j-(46*k+3)
            x = sw.gap(k, "010", n)
            y = sw.gap(k, "010", n+1)
            region = range(-1500, j+700)
            self.assertTrue(all(x[i] == base[i] for i in region))
            self.assertEqual([i for i in region if x[i] != y[i]], [j])
            self.assertEqual((x[j], y[j]), (1, 0))

    def test_reports(self):
        for i, t in enumerate((362, 684, 1029)):
            result = sw.probe(5, "010", i, 1100)
            self.assertEqual((result.site, result.first, result.phase), (234, t, 17))
        self.assertIsNone(sw.probe(5, "010", 1, 683))

    def test_first_example(self):
        w = sw.probe(0, "0", 0, 133, backend="python")
        self.assertEqual((w.site, w.first), (3, 132))

    def test_negative(self):
        with self.assertRaises(ValueError):
            sw.gap(0, "010", -1)
        with self.assertRaises(ValueError):
            sw.position(-2)
