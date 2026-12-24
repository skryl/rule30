import unittest

from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_product import (
    PULSE, Product, replay,
)
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import encode
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State


class ProductTest(unittest.TestCase):
    def test_only_delays_change(self):
        c = Product()
        tail = c.text('022144')
        q, word = c.slot(tail, 4)
        word = c.pool.pair(word, c.text('1' * ((4 - q) % 5)))
        body = tuple(c.pool.digit(word, i) for i in range(c.pool.length[word]))
        for k in range(11):
            self.assertEqual(body, encode(15*k+7, (0, 2, 2, 1, 4, 4)))

    def test_literal_source(self):
        self.assertEqual(len(PULSE), 102)
        out = replay([(1, 3)], 2, '01234')
        self.assertEqual((out.bits, out.sweeps, out.commands), (3153084, 126, 291645003))
        self.assertEqual(out.state, State(4, (0, 1, 2, 3, 4) + (4,)*7))

    def test_initial_register(self):
        self.assertEqual(replay([], 2, '310').state, State(4, (3, 1, 0, 4, 4)))
        with self.assertRaises(ValueError):
            replay([(-1, 0)], 3)
        with self.assertRaises(ValueError):
            replay([(1, -1)], 3)
        with self.assertRaises(ValueError):
            replay([], -1)


if __name__ == '__main__':
    unittest.main()
