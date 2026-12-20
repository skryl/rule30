"""Clock subtraction and a second instruction on the unedited binary orbit."""
from itertools import product
import unittest

from research.bobbin.logic_return.bobbin_logic_return_tail_mirror_pending import (
    install, replay, snapshot,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan


class Pending(unittest.TestCase):
    def test_no_input_promise(self):
        for k, n, m, h in product(range(2), range(2), range(2), range(4)):
            result = replay(k, n, m, h)
            expected = 'exhausted' if n == m and n+k == h else 'live'
            self.assertEqual(result.outcome, expected, (k, n, m, h))

    def test_interrupted(self):
        for k, n, m, h in ((2, 1, 1, 0), (2, 2, 1, 1), (2, 1, 2, 1),
                           (0, 2, 2, 3), (2, 2, 2, 3)):
            result = replay(k, n, m, h)
            self.assertEqual(result.outcome, 'live')
            self.assertTrue(result.history.endswith('04'))

    def test_later_clock(self):
        for k, n in ((0, 0), (0, 1), (1, 0), (2, 1), (1, 3)):
            result = replay(k, n, n, k+n)
            first = 15*n+15
            self.assertEqual(result.history[first:first+5], '11043')
            self.assertEqual(result.history[15*(n+k)+25:15*(n+k)+29], '1103')
            self.assertEqual(result.outcome, 'exhausted')
            self.assertEqual(result.sweeps, 15*(n+k)+30)
            self.assertLess(result.peak_nodes, 2500)

    def test_source_continuation(self):
        for k, n in ((0, 0), (1, 0), (0, 1)):
            for bits in ('', '1', '101', '00111010010'):
                self.assertEqual(snapshot(k, n, n, k+n, bits), scan(0, bits))

    def test_independent_fields(self):
        def size(k, n, m, h):
            raw, node = install(k, n, m, h)
            return raw.length[node]
        base = size(0, 0, 0, 0)
        self.assertEqual(size(1, 2, 3, 4), sum(size(*x) for x in [
            (1, 0, 0, 0), (0, 2, 0, 0), (0, 0, 3, 0), (0, 0, 0, 4)])-3*base)
        with self.assertRaises(ValueError):
            install(1, -1, 2, 0)
