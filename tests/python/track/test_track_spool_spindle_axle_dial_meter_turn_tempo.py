"""Check alternating signed updates and interventions on actual trajectories."""

from itertools import product
from pathlib import Path
from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE
from research.track.spool import spindle_axle_dial_meter_turn_tempo as tempo


class ClockTable(TestCase):
    def test_witness(self):
        # Rebuild both parts of the clock witness in the packed ray frame.
        upper = lower = 0
        for q in range(16):
            p, lo, d, hi = [(q >> i) & 1 for i in range(4)]
            u = ((0x4CFEB1C735D8 if p else 0x4CFEB1C737A8) + 4*(1-lo) +
                 2*(1 ^ d ^ (lo & (1-p))) + (1 ^ hi ^ (lo & p)))
            for k in range(129):
                if q == 0:
                    upper |= (u >> 10) << (41*k)
                self.assertEqual(u >> 10, (upper >> (41*k)) % (1 << 41))
                lower |= (u & 1023) << (10*(129*q+k))
                for t in range(96):
                    r = (t+6) % 96
                    a = (0x9A59EAA6154B51A2F3E52D2A >> r) & 1
                    b = (0x55651AE51ACCD1530A152B3F >> r) & 1
                    u |= (a+2*b) << 51
                    u = (u ^ ((u >> 1) | (u >> 2))) & ((1 << 51)-1)
        lean = Path(__file__).resolve().parents[3]/"Rule30"
        witness = (lean/"TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoClock.lean").read_text()
        self.assertIn("def upper := "+hex(upper), witness)
        self.assertIn("def lower := "+hex(lower), witness)


@skipUnless(EXE.is_file(), "build orbit_fast")
class Tempo(TestCase):
    def test_unbounded_stock(self):
        for p, x, y, a in product(range(2), repeat=4):
            z = tempo.endless(x, y, a, p=p)
            self.assertEqual(z.data[:3], f"{a}{y}{x}")
            visits = tempo.observe(z, 8)[-1]
            d, q = y, int(x == p)+2*(a ^ (p & (1-y)))
            for k, u in enumerate(visits):
                update = p ^ (k % 2)
                self.assertEqual((u.enable, u.gap, u.direction, u.value), (update, 0, d, q))
                if update:
                    q = (q+(1 if d else -1)) % 4
                else:
                    d ^= q % 2
                    self.assertEqual(u.direction_cell, d)
                self.assertEqual(u.written, q)
            self.assertEqual(visits[0][1:], visits[8][1:])

    def test_single_site(self):
        # The same generation chain is tested at two different times.
        z = tempo.endless(0, 0, 0)
        visits = tempo.observe(z, 8)[-1]
        for k in (0, 4):
            self.assertEqual(visits[k].value % 2, 1)
            low = tempo.observe(z, 8, flip=tempo.edit(k, "low"))[-1]
            self.assertEqual(low[k].direction_cell, 1-visits[k].direction_cell)
            self.assertEqual(low[k+1].direction, low[k].direction_cell)
            trial = tempo.observe(z, 8, flip=tempo.edit(k, "direction"))[-1]
            self.assertEqual(trial[k+1].value, visits[k+1].value)
            self.assertEqual(trial[k+1].direction, 1-visits[k+1].direction)
            self.assertEqual(trial[k+1].written, visits[k+1].written ^ 2)
            self.assertEqual([(r.value ^ v.value, r.direction ^ v.direction)
                              for r, v in zip(trial[k+1:], visits[k+1:], strict=True)],
                             [(2*int(i % 4 in (1, 2)), 1) for i in range(7-k+1)])

    def test_terminal(self):
        for p, x, y, a in product(range(2), repeat=4):
            z = tempo.endless(x, y, a, p=p)
            ordinary = tempo.observe(z, 3)[-1]
            for late in range(2):
                row = tempo.train(x, y, a, 3, p=p, tail=late)
                visits = tempo.observe(row, 3)[-1]
                self.assertEqual(visits[:3], ordinary[:3])
                extra = int(not p and not late)
                self.assertEqual(visits[3].gap, extra)
                self.assertEqual(visits[3].written, (ordinary[3].written+extra) % 4)

    def test_source(self):
        b = tempo.source(0, 0, 0, "00100")
        self.assertEqual((b.mark, b.lead), ((55, 1355112), 73))
        _, mark, before = tempo.observe(b.row, b.lead, mark=b.mark)
        _, seen, after = tempo.observe(b.row, b.lead, mark=b.mark, flip=b.mark)
        self.assertEqual((mark, seen), (1, 1))
        self.assertEqual(before[:-1], after[:-1])
        self.assertEqual(before[-1], tempo.Visit(897180, 1, 0, 1, 1, 0, 2))
        self.assertEqual(after[-1], tempo.Visit(897180, 1, 1, 0, 0, 1, 3))


if __name__ == "__main__":
    main()
