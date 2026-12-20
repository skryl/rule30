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
