from os import environ
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_loop as loop
from research.general.lamp_stop.carrier29_twist import Banks
from research.general.orbits.orbits import EXE


class DuetLoop(TestCase):
    bank = Banks("0", "1")

    def test_operands(self):
        for value in (0, 1, 2, 213, 214, 426, 427, 428, 5000, 123456):
            for short in (False, True):
                if short and value % 427:
                    continue
                size, word = loop.operand(value, short)
                self.assertEqual((len(word)-size) % 203, 0)
                self.assertEqual(488*(len(word)-size)+29*word.count("1"), 29*(16*value+1))
        with self.assertRaises(ValueError):
            loop.operand(1, True)
        with self.assertRaises(ValueError):
            loop.operand(-1, False)
        with self.assertRaises(ValueError):
            loop.observe(0, self.bank, 1, edit=0)

    @skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_extensions(self):
        bank = self.bank
        self.assertEqual(loop.ticks(bank), 30480)
        self.assertEqual(loop.width(bank), 42185)
        a = loop.board(0, bank, 2)
        b = loop.board(427, bank, 2)
        c = loop.board(427, bank, 3)
        size = 2*loop.width(bank)
        self.assertEqual(a.start, -1-size)
        self.assertEqual(a.data[:size], b.data[:size])
        self.assertEqual(a.right, b.right)
        self.assertEqual((len(b.data)-len(a.data)) % len(a.right), 0)
        self.assertEqual(b.start-c.start, loop.width(bank))
        self.assertTrue(c.data.endswith(b.data))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_overlapping(self):
        bank = self.bank
        stages = tuple(loop.schedule(427, bank, 7, True))
        self.assertLess(stages[-1].start+464+44, stages[0].start+464*427)
        observed = loop.observe(427, bank, 7)
        loop.check(observed, 427, bank)
        self.assertEqual(tuple(len(z.rounds)-1 for z in observed.registers), (427, 0, 1, 0, 1, 0, 1))
        changed = loop.observe(427, bank, 7, edit=2)
        loop.check(changed, 427, bank, 2)
        self.assertEqual(changed.registers[:2], observed.registers[:2])
        self.assertEqual(tuple(z.high for z in changed.registers), (1, 0, 1, 1, 0, 1, 0))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file() and environ.get("RULE30_BRIDGE_FULL"),
                "set RULE30_BRIDGE_FULL=1 for the 1.66-million-tick bootstrap")
    def test_general(self):
        for value in (0, 1, 214):
            observed = loop.observe(value, self.bank, 2, short=False)
            loop.check(observed, value, self.bank)
            self.assertEqual(tuple(z.high for z in observed.registers), (int(value > 0), int(not value)))


if __name__ == "__main__":
    main()
