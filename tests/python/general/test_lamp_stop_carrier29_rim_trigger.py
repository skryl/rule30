from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_trigger as trigger
from research.general.lamp_stop.carrier29_twist import Banks
from research.general.orbits.orbits import EXE


class CarryTrigger(TestCase):
    def test_bank(self):
        with self.assertRaises(ValueError):
            trigger.board("0", 0, Banks("0", "11"))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_all_outcomes(self):
        bank = Banks("111", "010")
        for bits in ("000", "001", "011", "111"):
            k = bits.count("1")
            for d in (0, 1):
                for edited in (True, False):
                    value, control, counts = trigger.observe(bits, d, bank, edit=edited)[1:]
                    self.assertEqual(value, k+d*(k % 2))
                    self.assertEqual(control, k+d < 2)
                    self.assertEqual(counts, (3 if control ^ edited else 1,))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_chain(self):
        first, next_bank = Banks("11", "00"), Banks("00", "11")
        for edited in (True, False):
            report = trigger.observe("1", 1, first, [next_bank, next_bank], edit=edited)
            self.assertEqual(report.adjusted, 2)
            self.assertEqual(report.pin, 0)
            self.assertEqual(report.counts, (2, 0, 2) if edited else (0, 2, 0))


if __name__ == "__main__":
    main()
