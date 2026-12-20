"""An unmodified steering word and its diagnostic one-cell restorations."""
import unittest

from research.general.lamp_stop import lamp_stop as stop
from research.quick_library.steer_word.quick_library_steer_word import seed


class LampStop(unittest.TestCase):
    def test_column(self):
        self.assertEqual(stop.first("101010101010"), 11)
        self.assertEqual(stop.first("0100000000000"), 12)
        self.assertIsNone(stop.first("100000000001"))
        self.assertIsNone(stop.first("101"))

    def test_physical_pair(self):
        a = stop.BASE
        b = a | (1 << stop.PIN)
        self.assertEqual([i+19 for i, (u, v) in enumerate(zip(seed(a).data, seed(b).data))
                          if u != v], [246])
        hit = stop.replay(a)
        quiet = stop.replay(b)
        self.assertEqual((hit.passes, hit.decision, hit.alarm), (43, 484, 768))
        self.assertEqual((quiet.passes, quiet.alarm), (44, None))
        self.assertEqual(hit.writes[:41], quiet.writes[:41])
        self.assertNotEqual(hit.writes[41], quiet.writes[41])
        self.assertEqual(len(hit.writes), 43)
        self.assertEqual(hit.writes[:2], (stop.Write(11, 51, 0, 10), stop.Write(22, 51, 1, 22)))

    def test_final_rewrite(self):
        for word, n in ((28, 1), (117, 2), (7, 3), (stop.BASE, 43)):
            r = stop.replay(word)
            self.assertIsNotNone(r.alarm)
            self.assertEqual(r.passes, n)
            self.assertEqual(r.word[:5], "11001")
            if n >= 2:
                low, high = r.writes[-2:]
                self.assertEqual((low.site, high.site), (49+n, 49+n))
                self.assertEqual((low.bit, high.bit), (0, 1))
                self.assertEqual(high.changed-low.changed, 12)
                self.assertEqual([s.arm for s in r.contacts[-2:]], [1, 0])

    def test_control_timing(self):
        hit = stop.replay(stop.BASE, compare=False)
        quiet = stop.replay(stop.BASE | (1 << stop.PIN), compare=False)
        self.assertEqual({r.veto for r in hit.contacts}, {0})
        self.assertEqual([r.site for r in hit.contacts], list(range(52, 95)))
        self.assertEqual(sum(r.arm for r in hit.contacts), 16)
        self.assertEqual(sum(r.early != r.late for r in hit.contacts), 17)
        self.assertEqual({r.high_before for r in hit.contacts}, {1, 3, 5})
        self.assertEqual([r.veto for r in quiet.contacts], [0]*43 + [1])
        last = quiet.contacts[-1]
        self.assertEqual((last.site, last.tick, last.veto), (95, 482, 1))

    def test_python(self):
        known = stop.replay(stop.BASE, backend="python")
        self.assertEqual(known.writes, stop.replay(stop.BASE, compare=False).writes)

    def test_edges(self):
        for x in (19, 37, 69):
            self.assertEqual(stop.replay(x).passes, 0)
        self.assertIsNone(stop.replay(2).alarm)
        self.assertIsNone(stop.replay(0).alarm)
        with self.assertRaises(ValueError):
            stop.replay(stop.BASE, limit=42)
