from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_adder import (
    ACTIVE, ARRIVAL, EMISSION, INCOMING, OUTGOING, bits, load, replay,
)
from research.bobbin.logic_return.bobbin_logic_return_race import RIGHT, read
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class AdderTests(TestCase):
    def test_dual(self):
        a, b = (4,)*5, (3, 1, 4, 3, 0)
        for d in range(5):
            self.assertEqual(drive(a, ACTIVE[d]), (a, ()))
            self.assertEqual(drive(b, ACTIVE[d]), (b, (d,)))
            self.assertEqual(drive(a, RIGHT[d]), (a, (d,)))
            self.assertEqual(drive(b, RIGHT[d]), (b, ()))
        self.assertEqual(INCOMING[1:]+'4', OUTGOING)
        self.assertEqual(ARRIVAL[1:]+'4', EMISSION)
        for path in (ARRIVAL, EMISSION):
            path = tuple(map(int, path))
            self.assertEqual(drive(path, (1,)), (path, (1, 1)))

    def test_handoff(self):
        target = (0, 4, 1, 3)
        for width, a, b in ((0, 0, 0), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)):
            raw, node = load(width, a, b, target)
            t = 0
            for _ in range(41*width+6):
                size = raw.length[node]
                raw, node = raw.sweep(node, t % 5)
                t += size
            self.assertEqual(read(raw, node, t), State(4, target+(4,)*(a+b)))

    def test_verdict(self):
        self.assertEqual(replay(1, 1, 1, 4).result, 'no highs')
        self.assertEqual(replay(1, 1, 0, 4).result, 'growing')

    def test_carry(self):
        self.assertEqual(replay(2, 3, 1, 16)[:5],
                         (89447421687999, 634870407696244, 109, 4, 'no highs'))
        self.assertEqual(replay(2, 3, 2, 16)[:5],
                         (89447386392954, 636551760590409, 109, 5, 'growing'))

    def test_width(self):
        self.assertEqual(bits(5, 4), (1, 0, 1, 0))
        for n, width in ((-1, 1), (4, 2), (0, -1)):
            with self.assertRaises(ValueError):
                bits(n, width)
