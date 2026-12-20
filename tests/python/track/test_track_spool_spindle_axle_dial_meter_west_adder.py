"""Raw full-adder replays, causal substitutions and memory returns."""

from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.track.spool import spindle_axle_dial_meter_west_adder as add
from research.transit.west import transit_west as west


class Table(TestCase):
    def test_all_eight_rows(self):
        for a, d, c in product(range(2), repeat=3):
            pulses = add.commands(1, a, d)
            self.assertEqual(len(pulses), 6)
            mid = west.operate(8*c, pulses[:4]) & 15
            self.assertEqual(mid >> 3, a ^ d ^ c)
            out = west.operate(mid, pulses[4:]) & 15
            self.assertEqual(out, 8*((a+d+c)//2))
            for edit in (0, 1):
                changed = west.operate(mid ^ (edit*8), pulses[4:]) & 15
                self.assertEqual(changed, out ^ (8*edit*(a ^ d)))

    def test_local_command_choices(self):
        base = add.commands(8, 0, 0)
        for j in range(8):
            for edge in (0, 2):
                mask = 1 << j
                operand = add.commands(8, mask if edge == 0 else 0, mask if edge == 2 else 0)
                changed = [i for i, (x, y) in enumerate(zip(base, operand, strict=True)) if x != y]
                self.assertEqual(changed, [6*j+edge])


@skipUnless(EXE.is_file(), "build orbit_fast")
class Physical(TestCase):
    def test_small(self):
        for a, d in product(range(8), repeat=2):
            z = add.observe(add.compact(3, a, d))
            self.assertEqual((z.first, z.second, z.value), (a, d, a+d))
            self.assertEqual(z.carry[0], 0)
            for j in range(3):
                pop = (a >> j & 1)+(d >> j & 1)+z.carry[j]
                self.assertEqual((z.sums[j], z.carry[j+1]), (pop % 2, pop//2))

    def test_two_registers_and_isolated_cause(self):
        for first, second in ((0, 9), (1, 8), (123, 17), (255, 31)):
            z = add.observe(add.transfer(8, 5, first, second))
            self.assertEqual(z.value & 255, (first-1) % 256)
            self.assertEqual(z.carry[8], int(first > 0))
            self.assertEqual(z.value >> 8, second+(first > 0))
        for n in (1, 3, 9, 19, 32):
            a = (5 << n) | ((1 << n)-1)
            x = add.compact(n+4, a, 0)
            before, after = add.observe(x), add.observe(x, flip=0)
            self.assertEqual((before.first, before.second), (after.first, after.second))
            self.assertEqual((before.value >> n, after.value >> n), (5, 6))
            self.assertEqual((before.carry[n], after.carry[n]), (0, 1))

    def test_recurrence(self):
        for a, d in product(range(2), repeat=2):
            x = add.compact(1, a, d)
            self.assertEqual(add.observe(x, after=4096), add.observe(x))
        x = add.compact(3, 1, 1)
        p = add.short_period(x)
        self.assertEqual(p, 4096)
        self.assertEqual(add.observe(x), add.observe(x, after=p))

    @skipUnless(PIN.is_file(), "build hidden_tile_pin")
    def test_source(self):
        for bit in (0, 1):
            x = add.linked(f"00{bit}00", "1", 9, 511, 0, crop=True)
            self.assertEqual((x.source, x.time), ((55, -25386), 53484))
            for edit in (None, "source"):
                z = add.observe(x, flip=edit)
                self.assertEqual((z.source, z.first, z.second), (bit, 511, 0))
                c = (1-bit) ^ int(edit == "source")
                self.assertEqual(z.carry, (c,)*10)
                self.assertEqual(z.value, 511+c)

    @skipUnless(PIN.is_file(), "build hidden_tile_pin")
    def test_uncropped(self):
        x = add.linked("00100", "1", 5, 12, 22)
        y = add.linked("00100", "1", 5, 12, 22, crop=True)
        self.assertTrue(x.row.data.endswith(y.row.data))
        self.assertEqual(add.observe(x), add.observe(y))


if __name__ == "__main__":
    main()
