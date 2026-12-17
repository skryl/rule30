import unittest

from research.flare.bobbin_eleven.flare_bobbin_eleven import replay
from research.flare.bobbin_two.flare_bobbin_two import install
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load


class BobbinEleven(unittest.TestCase):
    def test_trajectory(self):
        originals = (355, 399, 443, 520, 652, 883, 949, 1004, 1048, 1136, 1292)
        self.assertEqual([(t-29) % 11 for t in originals], [7]*10+[9])
        cases = {
            ("0", None): ("01", originals, 1292),
            ("0", "generated"): ("00", originals[:7]+(1092, 1268), 1479),
            ("0", "empty"): ("01", originals[:10], 1358),
            ("1", None): ("01", (), None),
        }
        for n in (0, 1, 13):
            x, y = install(n, load("0")), install(n, load("1"))
            self.assertEqual([i for i in range(-143, x.start+150) if x[i] != y[i]],
                             [x.start+40, x.start+48])
            for backend in ("auto", "python"):
                for (bit, change), expected in cases.items():
                    with self.subTest(n=n, backend=backend, bit=bit, edit=change):
                        u = replay(n, bit, edit=change, backend=backend)
                        self.assertEqual((u.moving_probes, u.packets_through_1292, u.upper),
                                         expected)
                        t = expected[2]
                        if t is None:
                            self.assertIsNone(u.first_open)
                            self.assertIsNone(u.first_00_end)
                            self.assertIsNone(u.spatial)
                        else:
                            self.assertEqual(u.first_open, 49)
                            self.assertEqual(u.first_00_end, t+56+26*n)
                            self.assertEqual(u.spatial, t+57+26*n)

    def test_invalid(self):
        for b, edit in (("", None), ("00", None), ("1", "generated"), ("0", "other")):
            with self.assertRaises(ValueError):
                replay(0, b, edit=edit)
