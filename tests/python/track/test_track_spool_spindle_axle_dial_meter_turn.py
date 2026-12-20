"""Two literal input bits, one generated NOR, two simultaneous consumers."""

from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.track.spool import spindle_axle_dial_meter_turn as turn


@skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Turn(TestCase):
    def test_literal(self):
        default = turn.layout(0, 0, 3)
        self.assertEqual((default.start, default.left, default.right), (-1567, "10", "0"))
        for x in (0, 1):
            for y in (0, 1):
                z = turn.layout(x, y, 3)
                self.assertEqual(z.start, default.start)
                changed = [i+z.start for i, (a, b) in
                           enumerate(zip(z.data, default.data, strict=True)) if a != b]
                self.assertEqual(changed, [7]*y+[8]*x)

    def test_coupled(self):
        cycles = {(0, 0): [6, 7, 0, 5, 2, 3, 4, 1],
                  (0, 1): [7, 2, 5, 0, 3, 6, 1, 4],
                  (1, 0): [6],
                  (1, 1): [7, 1]}
        for (x, y), seq in cycles.items():
            result, visits = turn.observe(x, y, 9)
            self.assertEqual(result.bit, int(not (x or y)))
            self.assertEqual(result.reports, (194,) if result.bit else ())
            self.assertEqual([s.mode for s in visits], [x or y]*10)
            self.assertEqual([s.pin for s in visits], [1-x]*9+[x])
            self.assertEqual([s.value for s in visits], [seq[k % len(seq)] for k in range(10)])

    def test_mode(self):
        result, visits = turn.observe(0, 0, 9, flip=True)
        self.assertEqual(result.bit, 1)  # sampled before the intervention
        self.assertEqual(result.reports, ())
        self.assertEqual([s.value for s in visits], [6, 1, 4, 7, 2, 5, 0, 3, 6, 1])
        self.assertEqual([s.mode for s in visits], [1]*10)
        self.assertEqual([s.pin for s in visits], [1]*9+[0])

    def test_tail(self):
        for x in (0, 1):
            result, visits = turn.observe(x, 1, 0, "RFR", tail=True)
            self.assertEqual(result.register, "0011")
            self.assertEqual(result.reports, (770,))
            self.assertEqual(visits, [turn.Release(157, 1-x, 1, 7)])


if __name__ == "__main__":
    main()
