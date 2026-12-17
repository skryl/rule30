import unittest

from research.compass_queue.flare_drift_scan.compass_queue_flare_drift_scan import install, replay, state, tape


class DriftScanTests(unittest.TestCase):
    def test_slots(self):
        m = 6
        quiet = install(tape(m))
        for i in range(m+1):
            x = install(tape(m, i))
            self.assertEqual((x.left, x.right, x.start), (quiet.left, quiet.right, quiet.start))
            self.assertEqual([j for j, b in enumerate(x.data) if b != quiet.data[j]], [572*i])
        busy = install("11"*(m+1))
        self.assertEqual(busy.data[::572], "0"*(m+1))

    def test_live(self):
        for m in (0, 1, 3):
            r = replay(m)
            self.assertIsNone(r.first)
            self.assertTrue(all(e.station is None for e in r.contacts))

    def test_all_positions(self):
        for m in range(4):
            for i in range(m+1):
                r = replay(m, i)
                n = 5*m+6+2*i
                self.assertEqual(r.first, 50+572*n)
                self.assertEqual([e.station for e in r.contacts], list(range(n, -1, -1)))
                self.assertEqual(r.contacts[2*m+2].tape, "01"*i+"001"+"01"*(m-i))
                self.assertEqual(r.contacts[2*m+2+2*i].tape, "001"+"01"*m)

    def test_python(self):
        for mark in (None, 0, 1):
            a = replay(1, mark, backend="python")
            b = replay(1, mark)
            self.assertEqual(a.contacts, b.contacts)
            self.assertEqual(a.clock, b.clock)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            tape(2, 3)
        with self.assertRaises(ValueError):
            install("0100")
        with self.assertRaises(ValueError):
            state(1, 14)
