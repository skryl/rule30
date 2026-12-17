import unittest

from research.double_tape.panel.double_tape_panel import Panel, slot
from research.double_tape.wave.double_tape_wave import (TAG, budget, certificates, finish, first,
                              minimum, replay, source)
from research.general.orbits.orbits import cone


class WaveTests(unittest.TestCase):
    def test_full_tables(self):
        certificates()

    def test_common_prefix_and_one_site_edit(self):
        d = minimum(4, 0)
        idle = replay(0, 0, 1, d)
        hit = replay(0, 0, 1, d, shorten=True)
        self.assertEqual(hit, replay(0, 0, 0, d))
        self.assertEqual(idle, replay(4, 0, 0, d))
        self.assertEqual(idle[:-1], hit[:-1])
        self.assertEqual(idle[-11:], TAG+"0")
        self.assertIsNone(first(hit[:-1]))
        self.assertEqual(first(hit), (finish(d), 1))
        self.assertEqual(first(idle), (finish(d), 0))

    def test_phased_exteriors_and_panel_agreement(self):
        a = source(0, 0, 0)
        for b, n, m in [(0, 0, 1), (4, 0, 1), (256, 1, 2)]:
            x = source(b, n, m)
            d = budget(b, n)
            self.assertEqual(cone(a, -8192, 0), cone(x, -8192, 0))
            hi = max(a.start+len(a.data), x.start+len(x.data))
            self.assertEqual(cone(a, hi, hi+303), cone(x, hi, hi+303))
            self.assertEqual(x[slot(n, m)+8*d], 0)
            self.assertEqual(x[slot(n, n)+8*d], 1)
            raw = Panel(b, n, m).crop(14)
            start = raw.start+8*d
            self.assertEqual(cone(x, start, start+len(raw.data)), raw.data)

    def test_reject_out_of_contract(self):
        with self.assertRaises(ValueError):
            source(0, 0, 1, minimum(0, 0)-1)
        with self.assertRaises(ValueError):
            source(0, 2, 1)
        with self.assertRaises(ValueError):
            replay(0, 0, 0, shorten=True)


if __name__ == "__main__":
    unittest.main()
