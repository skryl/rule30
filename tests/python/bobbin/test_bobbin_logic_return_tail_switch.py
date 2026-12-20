"""Literal binary source and Rule 30 readback for the two-selector instruction."""
from itertools import product
import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_switch as sw
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


def encode(bits):
    return ''.join('24'[int(c)] for c in bits)


class Source(unittest.TestCase):
    def sends(self, s, u, t, v):
        self.assertEqual(drive(tuple(map(int, s)), tuple(map(int, u))),
                         (tuple(map(int, t)), tuple(map(int, v))))

    def test_dispatch(self):
        for b, route in enumerate(sw.ROUTE):
            for i, token in enumerate(sw.EMIT):
                self.sends(route, token, route, str(i))
                for x, row in enumerate(sw.BLOCKS):
                    self.sends(route, row[i], route, str(i) if b == x else '')
            self.sends(route, '4', route, '24'[b])
            self.sends(route, sw.MIRROR, route, '42'[b])
            self.sends(sw.BEAT, '42'[b]+sw.OPENING, route, '')
            self.sends(route, sw.CLOSING+'24'[b], sw.RESET, '')
        self.sends(sw.RESET, sw.LATCH, sw.BEAT, '')

    def test_descendants(self):
        for b, d in product(range(2), repeat=2):
            left, right = (encode(sw.CHANGE[b][i]) for i in (1-d, d))
            self.sends(sw.ROUTE[b], '42'[d], sw.ROUTE[b], left)
            self.sends(sw.ROUTE[b], '24'[d], sw.ROUTE[b], right)
            self.sends(sw.BEAT, sw.START[b]+left+sw.ENTER[b], sw.ROUTE[d], '')
            self.sends(sw.ROUTE[d], sw.EXIT[b]+right+sw.STOP[b], sw.RESET, '')

    def test_unary(self):
        m = sw.Switch()
        for k, b in product((0, 5**22), range(2)):
            r = sw.observe(m.counted(5*k+b, '100'), 22)
            self.assertEqual(r.highs, '42'[b]+encode(sw.transform(b, '100'))+'24'[b])

    def test_nand_payload(self):
        for b, d in product(range(2), repeat=2):
            p = sw.replay([(7, d)], b, '001')
            result = 1-b*d
            target = encode(sw.transform(d, sw.transform(b, '001')))
            self.assertEqual(p.highs, '42'[result]+target+'24'[result])
            self.assertEqual(p.sweeps, 44)

    def test_exhaustion(self):
        for b in range(2):
            p = sw.replay([(7, 1)], b, halt=True)
            self.assertEqual(p.drained, b == 0)
            self.assertEqual(p.highs, '0' if b else '')
            self.assertEqual(p.bits, 607895669)
        r = sw.replay([(7, 1), (6, 1)], 1, halt=True)
        self.assertTrue(r.drained)
        self.assertEqual((r.sweeps, r.bits), (111, 13729825973019))

    def test_invalid(self):
        for bad in ([(16, 0)], [(2, -1)]):
            with self.assertRaises(ValueError):
                sw.script(bad)
        with self.assertRaises(ValueError):
            sw.replay([], 0, '10', halt=True)


class Wheel(unittest.TestCase):
    def test_independent_operands_and_gates(self):
        for mask, d, b in product(range(16), range(2), range(2)):
            code = sw.script([(mask, d)])
            self.assertEqual(len(code), 16)
            self.assertEqual(code[:8], sw.script([(0, d)])[:8])
            self.assertEqual(code[8:], sw.script([(mask, 0)])[8:])
            state = b
            for i, name in enumerate(code):
                state = sw.wheel.transition(state, name)
                if i == 7:
                    self.assertEqual(state, 2*b+d)
            self.assertEqual(state, (mask >> (2*b+d)) & 1)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), 'needs orbit_fast and hidden_tile_pin')
    def test_raw_pairs(self):
        # Keep the gate cone. The much larger all-time detector is checked in Lean.
        r = sw.physical([(7, 1), (6, 1)], 1, alarm=False)
        self.assertEqual(r.pairs, ((0, 1), (1, 1), (0, 0), (0, 1)))
        self.assertEqual((r.result, r.date, r.reports), (1, 6894844, None))


if __name__ == '__main__':
    unittest.main()
