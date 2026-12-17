import unittest

from research.compass_queue.flare_drift_scan.compass_queue_flare_drift_scan import replay as scan
from research.compass_queue.flare_drift_switch.compass_queue_flare_drift_switch import MODES, install, replay, spot


class DriftSwitchTests(unittest.TestCase):
    def test_delayed_pair(self):
        m, n = 2, 3
        sent = replay(m, n)
        live = replay(m, n, "live")
        self.assertEqual(sent.changes, live.changes)
        self.assertEqual(sent.changes, ())
        self.assertEqual(sent.contacts[:2*n], live.contacts[:2*n])
        self.assertEqual(sent.contacts[2*n].tape, "010111")
        self.assertEqual(sent.contacts[2*n+2*m].tape, "110101")
        self.assertEqual(sent.first, 14922)
        self.assertEqual(spot(m, n, 0), (3467, 5730))
        self.assertEqual(spot(m, n, 4), (5755, 4586))
        self.assertEqual(install(m, n, True).data, "0")
        self.assertEqual(install(m, n, False).data, "1")

    def test_late(self):
        for n in (1, 9, 25):
            a, b = spot(1, n, 0), spot(1, n, 2)
            self.assertEqual((a[1], b[1]), (3728, 3156))
            result = replay(1, n)
            self.assertEqual(result.first, 50+572*(2*n+13))
            self.assertEqual(result.contacts[2*n].tape, "0111")

    def test_interventions(self):
        for m in (0, 1, 2):
            n = 2
            sent, live = replay(m, n), replay(m, n, "live")
            for age in range(2*m+1):
                j = 2*n+age
                write = replay(m, n, "insert", age=age)
                erase = replay(m, n, "remove", age=age)
                self.assertEqual(write.contacts, live.contacts[:j]+sent.contacts[j:])
                self.assertEqual(erase.contacts, sent.contacts[:j]+live.contacts[j:])
                self.assertEqual(write.first, sent.first)
                self.assertEqual(erase.clock, live.clock)
                if age:
                    restore = replay(m, n, "restore", age=age)
                    self.assertEqual(restore.contacts, erase.contacts)
                    self.assertEqual(restore.clock, live.clock)

    def test_dual(self):
        for m in (0, 1):
            sent = replay(m, 7)
            wide = scan(m+2, m+2)
            self.assertEqual(sent.first, wide.first)
            self.assertEqual(sent.clock, wide.clock)
            self.assertNotEqual(sent.contacts[0].tape, wide.contacts[0].tape)

    def test_python(self):
        for mode in MODES:
            a = replay(1, 1, mode, backend="python")
            b = replay(1, 1, mode)
            self.assertEqual(a.contacts, b.contacts)
            self.assertEqual(a.raw, b.raw)
            self.assertEqual(a.clock, b.clock)

    def test_error(self):
        with self.assertRaises(ValueError):
            replay(2, 1, "restore", age=0)
        with self.assertRaises(ValueError):
            replay(2, 1, "insert", age=5)
