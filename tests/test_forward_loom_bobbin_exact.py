import unittest

from research.forward_loom_bobbin.circuit.forward_loom_bobbin_circuit import INPUTS, XOR, circuit
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import literal
from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import (
    EAST, FIVE, MORE, WEST, Y, Pool, dispatch, raw_dispatch,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load, send


class ExactTests(unittest.TestCase):
    def test_selectors(self):
        for p in (1, 3):
            for side, table in ((1, WEST), (3, EAST), (0, (FIVE, MORE))):
                for r, word in enumerate(table):
                    digits = tuple(map(int, word))
                    for _ in range(4):
                        q, digits = send(p, digits)
                        self.assertEqual(p, q)
                    self.assertEqual(digits, (r,) if p == side else ())

    def test_expanded(self):
        pool = Pool()
        node = pool.compile((), ())
        out = pool.execute(node, 0)
        word = ''.join(pool.symbol(node, i) for i in range(out.length))
        trial = list(literal(word, 7))
        digits = tuple(pool.digit(node, i) for i in range(pool.length[node]))
        self.assertEqual(trial[2][2], (1, digits))
        self.assertEqual(trial[7][0], out.terminal)
        self.assertEqual(trial[7][2], (4, (0,)))
        self.assertIsNone(out.empty)

    def test_compiled(self):
        pool = Pool()
        for bits in INPUTS:
            node = pool.compile(bits, XOR)
            out = pool.execute(node, len(bits)+len(XOR))
            self.assertEqual(out.length, 3385687533239721031)
            values = circuit(*bits, XOR)
            t = -1
            for b, report in zip(values, out.reports, strict=True):
                self.assertGreater(report.command, t)
                t = report.command
                self.assertEqual(t % 5, report.phase)
                self.assertEqual(report.phase, (1, 3)[b])
                self.assertEqual(report.appendant, (Y, '0')[b])
            self.assertLess(t, out.terminal)
            self.assertEqual(out.empty is not None, bool(bits[0] ^ bits[1]))
            if out.empty is not None:
                self.assertGreaterEqual(out.empty, out.terminal)

    def test_dispatch(self):
        for pair in (('10', '1001'), ('', '0'), ('111', '000')):
            low, high = (dispatch(*pair, b) for b in range(2))
            self.assertEqual(sum(x != y for x, y in zip(low, high, strict=True)), 2)
            for b in range(2):
                t, tape = raw_dispatch(*pair, b)
                self.assertEqual(t % 5, 0)
                self.assertEqual(tape, load(pair[b]))


if __name__ == '__main__':
    unittest.main()
