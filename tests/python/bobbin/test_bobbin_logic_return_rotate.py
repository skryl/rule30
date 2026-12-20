"""A partial sweep exchanges real populations between two programmed calls."""
from itertools import product
import unittest

from research.bobbin.logic_dial.bobbin_logic_dial import Binary, TABLE
from research.bobbin.logic_return.bobbin_logic_return_rotate import (
    CODES, count, pair, paths, recut, replay,
)


class Rotate(unittest.TestCase):
    def test_lengths(self):
        for k, n in zip(CODES, (55, 90, 90, 94)):
            for row in paths(k):
                self.assertEqual(tuple(map(len, row)), (n,)*4)
        self.assertEqual([count(i) for i in range(5)], [1, 7, 37, 187, 937])
        with self.assertRaises(ValueError):
            count(-1)

    def test_partial_sweep(self):
        for mask in product('01', repeat=5):
            w = ''.join(mask)
            raw = Binary()
            node = raw.literal(w)
            for t in range(5):
                for remain in range(w.count('1')+1):
                    out, new, end = recut(raw, node, t, remain)
                    n = end-t
                    self.assertEqual(w[n:].count('1'), remain)
                    bits = w[n:]+''.join(TABLE[(t+i) % 5] for i in range(n) if w[i] == '1')
                    self.assertEqual(out.bits(new), bits)
        with self.assertRaises(ValueError):
            recut(raw, node, 0, 6)

    def test_stages(self):
        self.assertEqual(replay('pop', 0, 5).next_counters, (5, 0))
        self.assertEqual(replay('push', 3, 2).next_counters, (3, 3))
        self.assertEqual(replay('swap', 8, 4).next_counters, (4, 8))
        self.assertEqual(replay('erase', 8, 4).next_counters, ())

    def test_two_calls_one_binary_run(self):
        r = pair('decX', 4, 6)
        self.assertEqual((r.next_counters, r.sweeps), ((3, 6), 145))
        self.assertEqual((r.initial_bits, r.total_commands), (51_393_748_643, 326_275_209_964))
        self.assertEqual(r.partial_commands, 875_756_195)
