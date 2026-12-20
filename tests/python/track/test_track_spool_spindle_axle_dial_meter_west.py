"""Actual generated source, scripted accumulator, carrier pair and enabled counter."""

from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE, cone
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.track.spool import spindle_axle_dial_meter_west as west


@skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Branch(TestCase):
    def test_full_board(self):
        x = west.layout("00100", "1")
        y = west.layout("00100", "1", crop=12)
        self.assertEqual(cone(x.row, y.row.start, y.row.start+len(y.row.data)), y.row.data)
        boundary = -28*(2*x.time+31)
        self.assertEqual(cone(x.row, x.row.start-30, boundary+1),
                         west._wall(0, x.row.start-30, boundary+31-x.row.start))
        self.assertEqual(west.observe(x, last=12), west.observe(y, last=12))

    def test_fork(self):
        for a in (0, 1):
            for b in (0, 1):
                x = west.layout(f"00{b}00", "1", armed=a, crop=12)
                z = west.observe(x, last=12)
                self.assertEqual((z.mark, z.initial, z.values), (b, 1-b, (b,)))
                self.assertEqual(z.outputs, ((b, a*b),)*13)
                for edit in ("source", "input", "decision"):
                    impact = west.observe(x, last=12, flip=edit)
                    self.assertEqual(impact.outputs, ((1-b, a*(1-b)),)*13)

    def test_program(self):
        script = tuple((i % 2, i) for i in range(16))
        for b in (0, 1):
            x = west.layout(f"00{b}00", "1", gates=script, crop=3)
            z = west.observe(x, last=3)
            expected = tuple(west.west.compute(script[:i+1], 1-b) for i in range(16))
            self.assertEqual(z.values, expected)
            self.assertEqual(z.outputs, ((expected[-1], expected[-1]),)*4)

    def test_motor(self):
        x = west.layout("00000", "1", armed=0, crop=8)
        y = west.layout("00100", "1", armed=0, crop=8)
        live = west.motor(x)
        self.assertEqual(live, (2, 1, 0, 3, 2, 1, 0, 3, 2))
        self.assertEqual(west.motor(y), (2,)*9)
        for edit in ("source", "input", "decision"):
            self.assertEqual(west.motor(x, flip=edit), (2,)*9)
            run = west.motor(y, flip=edit)
            self.assertTrue(all(b == (a-1) % 4 for a, b in zip(run, run[1:])))
        low = west.motor(x, flip="low")
        self.assertTrue(all((a ^ b) & 1 for a, b in zip(low, live, strict=True)))
        high = west.motor(x, flip="high")
        self.assertEqual(high, (live[0],)+tuple(s ^ 2 for s in live[1:]))

    def test_invalid_window(self):
        x = west.layout("00000", "1", crop=0)
        with self.assertRaises(ValueError):
            west.observe(x, last=1)
        with self.assertRaises(ValueError):
            west.motor(x, last=0)


if __name__ == "__main__":
    main()
