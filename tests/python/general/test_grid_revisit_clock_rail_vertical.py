"""The same eight samples at a single column on several unedited runs."""

import unittest
from itertools import product

from research.general.grid_revisit import grid_revisit_clock_rail_vertical as v


class VerticalAlarm(unittest.TestCase):
    def test_minimal(self):
        wave = v.idle()
        loop = wave+wave[:7]
        self.assertNotIn(v.WORD, loop)
        self.assertEqual(len(wave), v.PERIOD)
        self.assertEqual(max(v.slots()), 1394)
        for i, start in enumerate(v.slots()):
            self.assertEqual(loop[start:start+7], f"{i:07b}"[::-1])

    def test_external_reader(self):
        for z in (0, 1, 42):
            g = v.counter.layout(218*43, 218*z+44)
            for i in range(z+1):
                t = g.r-1913-v.PERIOD*(z-i)
                for sample in (t-1536, t):
                    self.assertEqual(v.read(43, z, sample), i)
                with self.assertRaises(ValueError):
                    v.read(43, z, t-1537)

    @unittest.skipUnless(v.EXE.is_file(), "needs orbit_fast")
    def test_two_literals(self):
        for a, b in product((0, 1), repeat=2):
            out = v.neighbor(a, b)
            self.assertEqual(out.site, 0)
            self.assertEqual(out.start, (None, 100527, 111222)[a+b])

    @unittest.skipUnless(v.counter.PIN.is_file() and v.EXE.is_file(), "needs native runners")
    def test_threshold(self):
        hit = v.arithmetic("")
        self.assertEqual((hit.site, hit.start, hit.end), (-6, 39394, 39401))
        self.assertIsNone(v.arithmetic("", inhibit=True).start)
        hit = v.arithmetic("", threshold=1)
        self.assertEqual(hit.start, 139879)
        self.assertEqual(v.read(0, 1, hit.start), 0)

    @unittest.skipUnless(v.counter.PIN.is_file() and v.EXE.is_file(), "needs native runners")
    def test_parity(self):
        for a in (0, 1):
            scan = v.parity("~", a)
            self.assertEqual(scan.start, (None, 224539)[a])

    @unittest.skipUnless(v.counter.PIN.is_file() and v.EXE.is_file(), "needs native runners")
    def test_restarted_count(self):
        for a in (0, 1):
            scan = v.adaptive("1?!", a)
            self.assertEqual(scan.controls, ("001", "110")[a])
            self.assertEqual(scan.start, (None, 258394)[a])
            changed = v.adaptive("1?!", a, flip=0)
            self.assertEqual(changed.controls, ("010", "101")[a])
            self.assertEqual(changed.start, (258394, None)[a])


if __name__ == "__main__":
    unittest.main()
