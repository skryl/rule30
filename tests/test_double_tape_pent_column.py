import unittest

from research.double_tape_pent.column.double_tape_pent_column import PERIOD, PULSE, certificate, changes, trace


class Column(unittest.TestCase):
    def test_all_ticks_and_initial_labels(self):
        maps = [(2, 4, 0, 1, 3), (0, 1, 0, 3, 3), (1, 3, 4, 1, 0)]
        for state in range(5):
            record = trace(maps, 3, state)
            s, zeros = state, []
            for op in maps:
                s = op[s]
                zeros.append(s == 0)
            self.assertEqual(record.zeros(), zeros)
            if state == 0:
                base = record
            self.assertEqual([i for i, (a, b) in enumerate(zip(base.bits, record.bits)) if a != b],
                             [i*PERIOD+PULSE for i in range(3) if base.zeros()[i] != zeros[i]])

    def test_lag_compares_only_the_target(self):
        maps = [(1, 0, 2, 3, 4)]
        hot, cold = (trace(maps, 4, s) for s in (1, 2))
        self.assertEqual(changes(hot.bits), [PERIOD*i+PULSE for i in (1, 2, 3)])
        self.assertEqual(changes(hot.bits, 2), [])
        self.assertEqual(changes(cold.bits), [])
        self.assertEqual(certificate(maps[0])[1] % 1024, 585)

    def test_input_limits(self):
        for maps, count, state in (([], 1, 0), ([range(5)], 0, 1), ([range(5)], 1, 5)):
            with self.assertRaises(ValueError):
                trace(maps, count, state)
        with self.assertRaises(ValueError):
            changes("0", 0)
