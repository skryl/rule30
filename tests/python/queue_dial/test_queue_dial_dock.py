import unittest

from research.queue_dial.dock.queue_dial_dock import GATE, MASKS, VETOES, contact, station, timer
from research.queue_dial.dual.queue_dial_dual import guards
from research.queue_dial.solo.queue_dial_solo import votes
from research.queue_dial.tri.queue_dial_tri import source


class DialDockTest(unittest.TestCase):
    def test_contacts(self):
        self.assertLess(GATE, 1 << 25)
        for m in MASKS:
            z = contact(m)
            self.assertEqual(votes(z), m)
            self.assertEqual(guards(z), (True, False))

    def test_stationary(self):
        for m in MASKS:
            _, reported = station(m)
            if source(m).halt is None:
                self.assertIsNone(reported)
            else:
                self.assertEqual(reported, 130*timer(m)+(1520 if m.startswith("11") else 1598))
        self.assertEqual(station("111", "python")[1], station("111")[1])

    def test_veto(self):
        for m, j in VETOES:
            self.assertIsNone(station(m, flip=j)[1])
        with self.assertRaises(ValueError):
            station("100", flip=35)
