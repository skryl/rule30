import unittest

from research.queue_dial.herald.queue_dial_herald import batch, labels, replay


class Herald(unittest.TestCase):
    def test_dates(self):
        for u in ("00", "10"):
            _, _, distinct, _, verdict = batch(u, 2)
            self.assertEqual((distinct, verdict), (4, int(u[0])))

    def test_polarities(self):
        a, b = replay("10", ""), replay("00", "")
        self.assertEqual(a.gate_tick, b.gate_tick)
        self.assertNotEqual(a.period, b.period)
        self.assertNotEqual(a.verdict, b.verdict)

    def test_bad(self):
        for u, x in (("0", "11"), ("", "x")):
            with self.assertRaises(ValueError):
                labels(u, x)
