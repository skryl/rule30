import unittest

from research.double_relay_bobbin_track.quiet_anchor_fork.double_relay_bobbin_track_quiet_anchor_fork import Fork, TWO, history, physical, replay


class ForkTest(unittest.TestCase):
    def test_held_and_split(self):
        for x in (2, 7):
            spec = Fork(x, 0, 4)
            record = replay(spec, 1, 7)
            self.assertEqual(record.launch, (0, spec.split, x & 1))
            self.assertEqual(record.cross, (1, spec.split-1, spec.split+1))
            self.assertEqual(len({(q.first, q.signal) for q in record.result}), 4)
            self.assertEqual(record.result[0][1:], record.result[-1][1:])

    def test_reduced(self):
        results = list(physical())
        self.assertEqual(len(results), 4)
        for x, y, rec in results:
            raw = int((x, y) == (0, 1))
            self.assertEqual(rec.launch, (197, 6895, raw))
            self.assertEqual(rec.cross, (261, 6831, 6959))
            self.assertEqual(rec.result[0].flips, ((197, 6895),))
            for (a, b), r in zip(((1, 1),)+TWO, rec.result):
                self.assertEqual(r.first, 17353 if raw ^ a else None)
                self.assertEqual(r.signal, 1 ^ raw ^ b)

    def test_variable_launch(self):
        specs = [Fork(0, n, 20-n) for n in range(21)]
        self.assertEqual(len({spec.due for spec in specs}), 1)
        self.assertEqual(len({spec.west(20) for spec in specs}), 1)
        self.assertEqual(len({spec.west(13) for spec in specs[:14]}), 1)
        self.assertEqual(len({spec.east(20) for spec in specs}), 21)

    def test_strict_history(self):
        for n in range(15):
            high = 1 << (2*n)
            self.assertEqual(history(0, n), history(high, n))
            self.assertNotEqual(history(0, n+1), history(high, n+1))
        low, high = Fork(0, 7, 5), Fork(1 << 14, 7, 5)
        self.assertEqual(low.cone().data[:low.east(0)+low.due+65],
                         high.cone().data[:high.east(0)+high.due+65])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            Fork(0, 1, 0)
        with self.assertRaises(ValueError):
            Fork(-1, 1, 1)
        with self.assertRaises(ValueError):
            Fork(0, 3, 5).west(2)
        with self.assertRaises(ValueError):
            replay(Fork(0, 3, 5), 3, 10)
        with self.assertRaises(ValueError):
            history(0, -1)


if __name__ == "__main__":
    unittest.main()
