from unittest import TestCase

from research.queue_veto.wire.queue_veto_wire import pairs, schedule, survey


class QueueVetoWire(TestCase):
    def test_generation(self):
        self.assertEqual(pairs("0110"), "10010110")
        ts = schedule("101")
        self.assertEqual(len(ts), 7)
        self.assertTrue(all(a < b for a, b in zip(ts, ts[1:])))
        self.assertEqual(ts[-1]-ts[0], 3298)
        self.assertEqual(len(schedule("10000011"*18)), 289)

    def test_every_assignment(self):
        expected = ((-8,), (-14, -16), (-18, -20, -26), (-26, -27, -30, -31))
        for n, sites in enumerate(expected, 1):
            _, actual, table = survey(n)
            self.assertEqual(actual, sites)
            self.assertEqual(len(table), 1 << n)
            self.assertEqual(len({labels for labels, _ in table.values()}), 1 << n)
            for cut in range(n):
                groups = {}
                for word, (labels, _) in table.items():
                    polar = int(word[cut]) ^ int(labels[cut])
                    self.assertEqual(polar, groups.setdefault(word[:cut], polar))
            if n <= 2:
                self.assertEqual((sites, table), survey(n, "python")[1:])

    def test_domain(self):
        with self.assertRaises(ValueError):
            survey(0)
        with self.assertRaises(ValueError):
            schedule("12")
