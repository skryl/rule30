from os import environ
from unittest import TestCase, main, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.general.lamp_stop import carrier29_rim_duet_bridge as b
from research.general.lamp_stop.carrier29_twist import Banks
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


class DuetBridge(TestCase):
    def test_plate(self):
        self.assertEqual(len(b.PLATE), 199)
        self.assertEqual(int(b.PLATE, 2), 0x49310A0F79262141EF24C4283DE4988507BC9310C68C5EB173)
        with self.assertRaises(ValueError):
            b.board("0", (Banks("0", ""),))
        with self.assertRaises(ValueError):
            b.observe("1", (Banks("1", "0"),), edit=1)

    def test_short_restore(self):
        target = "11100010"
        for ticks in (0, 8, 29, 30, 488):
            plain = b._undo(target, 5, ticks, False)
            full = b._undo(target, 5, ticks, True)
            self.assertEqual(len(full), len(target)+3*ticks)
            self.assertTrue(full.endswith(plain))

    @skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_packing(self):
        banks = Banks("1", "0")
        a, c = (b.board(bit, (banks,)) for bit in "01")
        span = 10841+31344+9728
        self.assertEqual((a.start, a.left, a.right), (c.start, c.left, c.right))
        self.assertEqual((a.start, a.left, len(a.right)), (-1-715*16-span, "0", 35))
        self.assertEqual(a.data[:span], c.data[:span])
        self.assertNotEqual(a.data[span:], c.data[span:])
        other = b.board("0", (Banks("0", "1"),))
        self.assertEqual(a.data[-(715*16+35+9927):], other.data[-(715*16+35+9927):])
        target = "1001101001011"
        for bank in (Banks("", ""), banks):
            repeated = Banks(bank.positive*8, bank.zero*8)
            self.assertEqual(b._bank(bank, target, False), b.q.renewal.bank_payload(repeated, target))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_contact(self):
        commands = (Banks("0", "1"),)
        for bit in "01":
            for edit in (None, 0):
                with self.subTest(bit=bit, edit=edit):
                    report = b.observe(bit, commands, edit=edit)
                    b.check(report, bit, commands, edit)
                    first, second = report.registers
                    self.assertEqual(first.high, int(bit))
                    self.assertEqual(first.selected, first.high ^ (edit == 0))
                    self.assertEqual(second.high, 1-first.selected)
                    self.assertEqual(first.terminal.pair, (1+int(bit)) ^ (2 if edit == 0 else 0))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_repeated(self):
        cases = [
            ("11", (Banks("011", "001"), Banks("1", "0")), (2, 2, 1)),
            ("", (Banks("01", "11"), Banks("00", "01")), (0, 2, 0)),
            ("0", (Banks("", ""), Banks("0", "1")), (0, 0, 1)),
        ]
        for bits, commands, counts in cases:
            with self.subTest(bits=bits, commands=commands):
                report = b.observe(bits, commands)
                b.check(report, bits, commands)
                self.assertEqual(tuple(len(r.rounds)-1 for r in report.registers), counts)
                changed = b.observe(bits, commands, edit=1)
                b.check(changed, bits, commands, edit=1)
                self.assertEqual(report.registers[0], changed.registers[0])
                self.assertNotEqual(report.registers[2].high, changed.registers[2].high)

    @skipUnless(EXE.is_file() and PIN.is_file() and environ.get("RULE30_BRIDGE_DOCK"),
                "set RULE30_BRIDGE_DOCK=1 for four 3.4-million-tick physical replays")
    def test_dock(self):
        commands = (Banks("1", "0"),)
        for edit in (None, 0):
            for bit in "01":
                with self.subTest(bit=bit, edit=edit):
                    report = b.observe(bit, commands, alarm=True, edit=edit)
                    b.check(report, bit, commands, edit)
                    self.assertEqual(report.alarm_date, 3439466)
                    self.assertEqual(bool(report.hits), (bit == "0") ^ (edit == 0))


if __name__ == "__main__":
    main()
