"""Check the full shared NOR and raw two-tick counter write."""

from pathlib import Path
from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.track.spool import spindle_axle_dial_meter_turn_pulse as pulse


class ClockTable(TestCase):
    def test_lean_certificate(self):
        # Rebuild the changing five-bit strip independently of the saved witness.
        witness = 0
        for q in range(16):
            p, lo, d, hi = [(q >> i) & 1 for i in range(4)]
            u = (0x4CE4A6BAFF00+(8 if p else 24)+4*int(p == lo)+2*(p ^ d)+1-hi)
            for k in range(129):
                witness |= (u & 31) << (5*(129*q+k))
                for t in range(96):
                    r = (t+6) % 96
                    a = (0x9A59EAA6154B51A2F3E52D2A >> r) & 1
                    b = (0x55651AE51ACCD1530A152B3F >> r) & 1
                    u |= (a+2*b) << 51
                    u = (u ^ ((u >> 1) | (u >> 2))) & ((1 << 51)-1)
        lean = Path(__file__).resolve().parents[3]/"Rule30"
        self.assertIn("def lower := "+hex(witness),
                      (lean/"TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseClock.lean").read_text())


@skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Pulse(TestCase):
    def test_data(self):
        for p in (0, 1):
            for x in (0, 1):
                for y in (0, 1):
                    z = pulse.train(x, y, 5, p=p)
                    _, nor, _, out = pulse.observe(z, 5)
                    self.assertEqual(nor, int(not (x or y)))
                    d = p ^ x ^ y
                    v = x+2*int(p == x and y)
                    for k, visit in enumerate(out):
                        enabled = p ^ int(k == 5)
                        self.assertEqual((visit.enable, visit.direction, visit.value),
                                         (enabled, d, v))
                        if enabled:
                            v = (v+(1 if d else -1)) % 4
                        else:
                            d ^= v % 2
                        self.assertEqual(visit.written, v)

    def test_write_reread(self):
        z = pulse.train(1, 0, 4)
        out = pulse.observe(z, 4)[-1]
        for k in range(4):
            for kind, bit in (("low", 1), ("high", 2)):
                trial = pulse.observe(z, 4, flip=pulse.edit(k, kind))[-1]
                self.assertEqual(out[k].written, out[k+1].value)
                # The low bit can also change the high bit before the reread.
                self.assertEqual((trial[k+1].value ^ out[k+1].value) & bit, bit)
            trial = pulse.observe(z, 4, flip=pulse.edit(k, "enable"))[-1]
            self.assertEqual(trial[k].written, out[k].value)

    def test_source(self):
        b = pulse.source(0, 0, "00100")
        for flip in (None, b.mark):
            _, nor, mark, out = pulse.observe(b.row, b.lead, mark=b.mark, flip=flip)
            self.assertEqual((nor, mark, b.lead), (1, 1, 73))
            self.assertEqual([a.value for a in out], [k % 4 for k in range(74)])
            self.assertEqual([a.written for a in out[:-1]], [k % 4 for k in range(1, 74)])
            self.assertEqual(out[-1], pulse.Visit(897181, int(flip is None),
                                                1, 1, 2 if flip is None else 1))


if __name__ == "__main__":
    main()
