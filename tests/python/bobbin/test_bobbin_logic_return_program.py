from unittest import TestCase

from research.bobbin.logic_return.bobbin_logic_return_program import (
    CALLER, EXAMPLE, GROW, PATH, REPLY, STILL, Compiler, replay, run, spare, units,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


def follow(path, digits):
    result = []
    w = tuple(map(int, digits))
    for p in path:
        q, w = send(int(p), w)
        result.append(str(q))
    return ''.join(result), ''.join(map(str, w))


class ProgramTests(TestCase):
    def test_units(self):
        self.assertEqual([units(n) for n in range(5)], [0, 1, 6, 31, 156])
        self.assertEqual(follow(GROW, '0'), (GROW, '00000'))
        self.assertEqual(follow(STILL, '0'), (STILL, '0'))

    def test_two_live_paths(self):
        for b in (0, 1):
            self.assertEqual(CALLER[b]+'0', '0'+REPLY[b])
            for m in range(9):
                self.assertEqual(follow(PATH[b], '0'*(5*m+b)), (REPLY[b], '0'*m))
                for i in (13, 14):
                    self.assertEqual(follow(spare(i)[b], '0'*m), (spare(i)[b], '0'*m))

    def test_reads(self):
        # All three words must come from the selected controller.
        for side in ('x', 'y'):
            cc = Compiler()
            menu = (('13', '2', '31'), ('41', '132', '242'))
            a, c = (tuple(map(cc.text, words)) for words in menu)
            banks = cc.read(side, a, c)
            for b in (0, 1):
                x = 5*3+b if side == 'x' else 3
                y = 5*7+b if side == 'y' else 7
                result = replay(*cc.install(banks, x, y), 50)
                l, m, r = menu[b]
                self.assertEqual(result.cursor, 0)
                self.assertEqual(result.highs, tuple(map(int, l+'0'*3+m+'0'*7+r)))

    def test_writes(self):
        cc = Compiler()
        a = tuple(map(cc.text, ('4', '13', '2')))
        for side in ('x', 'y'):
            result = replay(*cc.install(cc.put(side, a), 4, 5), 50)
            x, y = (21, 5) if side == 'x' else (4, 26)
            self.assertEqual(result.cursor, 0)
            self.assertEqual(result.highs, tuple(map(int, '4'+'0'*x+'13'+'0'*y+'2')))

    def test_halt_and_live(self):
        halted = run(EXAMPLE, 2, 1, 1)
        self.assertEqual(halted.sweeps, 150)
        self.assertEqual(halted.length, 75405028731630)
        self.assertEqual(halted.commands, 1604643118785600)
        self.assertEqual((halted.cursor, halted.highs), (0, ()))
        live = run(EXAMPLE, 1, 1, 1)
        self.assertEqual((live.cursor, live.highs), (0, (0,)))
        padded = run((), 1, 0, 0)
        self.assertEqual((padded.cursor, padded.highs), (0, ()))

    def test_errors(self):
        with self.assertRaises(ValueError):
            units(-1)
        with self.assertRaises(ValueError):
            Compiler().program(EXAMPLE, -1)
        with self.assertRaises(ValueError):
            Compiler().program((('bad',),), 1)
