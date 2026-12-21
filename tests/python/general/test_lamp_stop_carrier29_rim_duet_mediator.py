from itertools import product
from os import environ
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_mediator as relay
from research.general.orbits.orbits import EXE


class DuetMediator(TestCase):
    def test_operand(self):
        self.assertEqual(relay.header(None), "")
        self.assertEqual(len(relay.header("")), 84)
        with self.assertRaises(ValueError):
            relay.header("I2N")
        for op, expected in zip("IN01", ((0, 1), (1, 0), (0, 0), (1, 1)), strict=True):
            word = relay.WORDS[op]
            self.assertEqual(len(word), 88)
            self.assertEqual(tuple(relay.action(op, bit) for bit in (0, 1)), expected)
            other = relay.WORDS[relay.SWAP[op]]
            self.assertEqual(word[1:], other[1:])
            self.assertEqual(int(word[0]) ^ int(other[0]), 1)

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_path(self):
        for program, bit, stamp, force in product((None, "INI"), "01", (0, 1), (0, 1)):
            with self.subTest(program=program, bit=bit, stamp=stamp, force=force):
                report = relay.observe(bit, program, stamp=stamp, force=force)
                relay.check(report, bit, program, stamp=stamp, force=force)
                self.assertEqual(report.next_high, int(bit) ^ stamp ^ force ^ (program is not None))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_dynamic(self):
        program = "NINI01N"
        for bit in "01":
            report = relay.observe(bit, program)
            relay.check(report, bit, program)
            for i in range(len(program)):
                changed = relay.observe(bit, program, edit=i)
                relay.check(changed, bit, program, edit=i)
                self.assertEqual(report.commands[:i+1], changed.commands[:i+1])
                self.assertEqual(report.commands[i+1] == changed.commands[i+1],
                                 bool(report.commands[i]))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file() and environ.get("RULE30_MEDIATOR_FULL"),
                "set RULE30_MEDIATOR_FULL=1 for eight full detector replays")
    def test_detector(self):
        for bit, stamp, force in product("01", (0, 1), (0, 1)):
            report = relay.observe(bit, stamp=stamp, force=force, alarm=True)
            relay.check(report, bit, stamp=stamp, force=force)
            self.assertEqual(report.alarm_date, 3_455_178)


if __name__ == "__main__":
    main()
