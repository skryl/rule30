"""Time-coded zero reaches a stationary program without an external branch."""

from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE, sample
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.track.spool import spindle_axle_dial_meter_guard as guard


@skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Guard(TestCase):
    def test_stationary(self):
        xs = [guard.layout(f"00{bit}00", "1", [(12, 0, 1)], "RHFR10R", close=True)
              for bit in (0, 1)]
        self.assertEqual(xs[0].time, xs[1].time)
        self.assertEqual(xs[0].source, xs[1].source)
        self.assertEqual(xs[0].row.start, xs[1].row.start)
        for i, x in enumerate(xs):
            self.assertEqual(sample(x.row, [(*x.source, 1)])[1], [str(i)])
            z = guard.observe(x)
            self.assertEqual(z.bit, 1-i)
            self.assertEqual(z.register, ("11100100", "00011100")[i])
            self.assertEqual(z.reports, (x.time+193+864*i,))

    def test_intervene(self):
        x = guard.layout("00100", "1", [(12, 0, 1)], "RFR", close=True)
        raw = guard.observe(x)
        source = guard.observe(x, flip="source")
        contact = guard.observe(x, flip="contact")
        self.assertEqual((raw.bit, source.bit, contact.bit), (0, 1, 0))
        self.assertEqual(source.register, "1100")
        self.assertEqual(contact.register, source.register)
        self.assertEqual(source.reports, (x.time+193,))
        self.assertEqual(contact.reports, source.reports)
        self.assertEqual(raw.reports, (x.time+769,))

    def test_signed(self):
        x = guard.layout("00100", "1", [(12, 0, 1), (12, 0, -1)], "R", close=True)
        z = guard.observe(x, extra=500)
        self.assertEqual(z.bit, 1)
        self.assertEqual(z.reports, (x.time+193,))


if __name__ == "__main__":
    main()
