from itertools import product
import unittest

from research.two_feedback.switch.two_feedback_switch import (
    END, FINALS, MAPS, TOP, Rule, bits, certificates, compile_board, decode, replay,
)


class SwitchTest(unittest.TestCase):
    def test_code(self):
        self.assertEqual(len(list(certificates())), 8)
        self.assertEqual(len(FINALS), 16)
        for level in range(4):
            y, pc = decode(level)
            self.assertEqual(bits(y, pc), level)
            self.assertEqual(decode(MAPS[0][level]), (1-pc, y))
            for w in (TOP, END):
                j = level
                for q in w:
                    j = MAPS[q][j]
                self.assertEqual(j, (2, 1, 2, 1)[level])
            for mask, w in FINALS.items():
                j = level
                for q in w:
                    j = MAPS[q][j]
                self.assertEqual(j, 0 if (mask >> level) & 1 else 2)

    def test_shared_prefix(self):
        rules = (Rule(0, MAPS[0], 12),)
        rows = [compile_board(rules, 1, y, pc)[0] for y, pc in product((0, 1), repeat=2)]
        self.assertEqual(len({r.data[:-102] for r in rows}), 1)

    def test_exchange_and_edits(self):
        rules = (Rule(1, MAPS[1], 12), Rule(0, MAPS[0], 9))
        for x, y, pc in ((0, 0, 0), (1, 3, 1), (2, 2, 0), (2, 1, 1)):
            row, times = compile_board(rules, x, y, pc)
            tick = 13*((len(row.data)-102)//72)+4
            for e in (None, (0, "pc"), (0, "y"), (x, "y")):
                trace = replay(row, times, e)
                self.assertEqual(len(trace.samples), x+1)
                v, b = y, pc
                for i, s in enumerate(trace.samples):
                    self.assertEqual(s.tick, times[i])
                    self.assertEqual(s.x_zero, i == x)
                    self.assertEqual(s.pc, b)
                    self.assertEqual(s.y_zero, v == 0)
                    edited = e is not None and i == e[0]
                    self.assertEqual(s.exchanged_pc, (v > 0) ^ edited)
                    self.assertEqual(s.exchanged_zero, b ^ edited)
                    if edited and v <= 1:
                        b, v = 1-b, 1-v
                    if i < x:
                        if v > 1:
                            v -= 1
                        else:
                            v, b = decode(rules[i % 2].transfer[bits(v, b)])
                accept = (rules[x % 2].accept >> bits(v, b)) & 1
                self.assertEqual(trace.hits, (tick,) if accept else ())
