import unittest

from research.flare.bobbin.flare_bobbin import install
from research.flare.bobbin_single.flare_bobbin_single import replay
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load, raw, scan


class BobbinSingle(unittest.TestCase):
    def test_source(self):
        pos, neg = raw(load("0"), 12), raw(load("1"), 12)
        self.assertTrue(all(pos[:12]))
        self.assertEqual(pos[12], "")
        self.assertEqual([scan(t, pos[t]) for t in (0, 2, 9)],
                         [(1, (1,)), (1, (3,)), (2, ())])
        self.assertEqual(neg[5], neg[0])
        self.assertEqual([scan(t, w) for t, w in enumerate(neg)], [(1, (2,))]*13)

    def test_packets(self):
        cases = {
            ("0", None): ("001", (355, 476, 1081, 1136, 1292), 1292),
            ("0", "generated"): ("000", (355, 476, 806, 993, 1103, 1158), 1589),
            ("0", "empty"): ("001", (355, 476, 1081, 1136), 1501),
            ("1", None): ("100", (), None),
        }
        for n in (0, 1, 13):
            a, b = install(n, load("0")), install(n, load("1"))
            self.assertEqual([i for i in range(-143, n*13+155) if a[i] != b[i]],
                             [41+13*n])
            for engine in ("auto", "python"):
                for (bit, edit), expected in cases.items():
                    with self.subTest(n=n, engine=engine, bit=bit, edit=edit):
                        r = replay(n, bit, edit=edit, backend=engine)
                        self.assertEqual((r.probes, r.completions_through_1292, r.upper),
                                         expected)
                        t = expected[-1]
                        if t is None:
                            self.assertIsNone(r.first_00_end)
                        else:
                            self.assertEqual(r.lower, t+26)
                            self.assertEqual(r.first_00_end, t+56+26*n)
                            self.assertEqual(r.spatial, t+57+26*n)

    def test_invalid(self):
        for b, edit in (("00", None), ("1", "generated"), ("0", "other")):
            with self.assertRaises(ValueError):
                replay(0, b, edit=edit)
