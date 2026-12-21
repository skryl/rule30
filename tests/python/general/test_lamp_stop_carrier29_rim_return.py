from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import carrier29_rim_return as transfer
from research.general.lamp_stop.carrier29_twist import Banks
from research.general.orbits.orbits import EXE


class RimReturn(TestCase):
    def test_geometry(self):
        commands = [Banks("10", "11"), Banks("1", "0")]
        a, b = (transfer.board(bits, commands) for bits in ("10", "00"))
        width = 2*6816+3*3918
        self.assertEqual(len(a.data), width+5*715+35)
        self.assertEqual(a.data[:width], b.data[:width])
        self.assertEqual((a.left, a.right, a.start), (b.left, b.right, b.start))
        with self.assertRaises(ValueError):
            transfer.board("00", [Banks("1", "00")])
        with self.assertRaises(ValueError):
            transfer.observe("1", commands, edit=2)

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_empty_bank_with_continuation(self):
        self.assertEqual(transfer.reg.preload(0, 0, "101001"), "101001")
        commands = [Banks("", ""), Banks("0", "1")]
        _, observed, tally = transfer.observe("1", commands)
        self.assertEqual((observed, tally), ("10", (1, 0, 1)))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_composition(self):
        commands = [Banks("00", "11"), Banks("01", "11"), Banks("11", "10")]
        for bits, index, pins, counts in [
            ("101", None, "101", (2, 0, 2, 2)),
            ("101", 0, "111", (2, 2, 1, 2)),
            ("000", 1, "011", (0, 2, 2, 2)),
            ("101", 2, "101", (2, 0, 2, 1)),
        ]:
            _, observed, tally = transfer.observe(bits, commands, edit=index)
            self.assertEqual((observed, tally), (pins, counts))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_overlapping_departures(self):
        # The 70th pulse is still en route when the next register is ready.
        self.assertGreater(3886+58*70, 4893+2839)
        for index in (None, 0):
            _, observed, tally = transfer.observe("1"*70, [Banks("0", "1")], edit=index)
            self.assertEqual((observed, tally), ("1", (70, int(index == 0))))


if __name__ == "__main__":
    main()
