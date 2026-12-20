"""The same generated release drives two different live controls."""

from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.track.spool import spindle_axle_dial_meter_dual as dual


@skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Dual(TestCase):
    def test_charge(self):
        for n, tail in [(0, False), (0, True), (2, False), (2, True)]:
            ctrl, visits = dual.observe(n, "RFR", tail=tail)
            self.assertEqual(ctrl.bit, int(n > 0 or tail))
            self.assertEqual(ctrl.register, ("0011", "1100")[ctrl.bit])
            self.assertEqual(ctrl.reports, (1347-576*ctrl.bit,))
            self.assertEqual([s.pin for s in visits], [1]*n+[int(tail)])
            self.assertEqual([s.tick for s in visits],
                             [576+12288*k for k in range(n+1)])

    def test_cycle_and_freeze(self):
        original, visits = dual.observe(8, "RFR")
        altered, frozen = dual.observe(8, "RFR", flip=True)
        self.assertEqual([s.value for s in visits], [2, 5, 0, 3, 6, 1, 4, 7, 2])
        self.assertEqual([s.pin for s in visits], [1]*8+[0])
        self.assertEqual([s.value for s in frozen], [2]*9)
        # The first row is sampled before the edit.
        self.assertEqual([s.pin for s in frozen], [1]+[0]*7+[1])
        self.assertTrue(all(s.mode for s in visits+frozen))
        self.assertEqual((original.bit, altered.bit), (1, 0))
        self.assertEqual((original.reports, altered.reports), ((771,), (1347,)))

    def test_unmodified_program(self):
        a = dual.layout(0, "RFR")
        b = dual.layout(3, "RFR")
        self.assertEqual((a.left, a.right, a.start), ("10", "0", -2723-1152*3))
        self.assertEqual(a.start, b.start)
        self.assertEqual(a.data[:-16], b.data[:-16-20*1024*3])
        self.assertEqual(a.data[-16:], b.data[-16:])


if __name__ == "__main__":
    main()
