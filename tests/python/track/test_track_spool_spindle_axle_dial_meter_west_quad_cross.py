"""Literal observations on the complete 64- and 240-tick devices."""

from itertools import product
from pathlib import Path
import re
from unittest import TestCase, main, skipUnless

from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN
from research.track.spool import spindle_axle_dial_meter_west_quad_cross as cross


class Compiler(TestCase):
    def test_table_agrees_with_lean(self):
        path = Path(__file__).resolve().parents[3] / "Rule30"
        file = next(path.glob("TrackSpool*LoomQuadCrossTable.lean"))
        packed = [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", file.read_text())]
        self.assertEqual(packed, [a + (b << 7) + (c << 10) + (d << 17) + (e << 20)
                                  for a, b, _, c, d, _, e in cross.plans()])
        self.assertEqual(len(packed), 256)
        for k in range(256):
            self.assertEqual(cross.encode(cross.table(k)), k)
            legs = list(cross.legs(k))
            self.assertEqual(sum(len(s) for s, _ in legs), 240)
            self.assertEqual(2*sum(d for _, d in legs), 116)

    def test_program_data_separation(self):
        code = ["turn", 68, 101, 255, "turn"]
        x = cross.finite(code)
        n = 364*3+94*2
        self.assertEqual((x.row.start, len(x.row.data)), (1-n, n+16))
        self.assertEqual((x.row.left, x.row.right), ("0", "0"))
        for v, pins in enumerate(([], [8, 10], [16], [8, 10, 16])):
            y = cross.finite(code, v)
            self.assertEqual([i for i in range(1-n, 17) if x.row[i] != y.row[i]], pins)
        with self.assertRaises(ValueError):
            cross.parse("256")
        with self.assertRaises(ValueError):
            cross.finite([-1])


@skipUnless(EXE.is_file(), "build orbit_fast")
class Physical(TestCase):
    def test_1024_transitions(self):
        for k, r in product(range(256), range(4)):
            z = cross.observe(cross.finite([k], r))
            self.assertEqual(z.states, (r, (k >> (2*r)) & 3))
            self.assertEqual(z.copies, tuple(s % 2 for s in z.states))
            self.assertEqual(z.terminal, (240, -116, -108))

    def test_transfer(self):
        for a in range(4):
            x = cross.finite(["turn"]*8, a)
            for k in (None, 2, 7):
                z = cross.observe(x, flip=k)
                self.assertEqual(z.states[0], a)
                for i, bits in enumerate(z.transfers):
                    v = z.states[i] ^ (2 if k == i else 0)
                    l, h = v % 2, v // 2
                    self.assertEqual(bits, (h, 1-h, 1-h, l))
                    self.assertEqual(z.states[i+1], (1-h)+2*l)
                self.assertEqual(z.terminal, (512, -232, -224))

    @skipUnless(PIN.is_file(), "build hidden_tile_pin")
    def test_real_source(self):
        for bit in (0, 1):
            x = cross.linked(f"00{bit}00", "1", ["turn", cross.parse("swap")], 1)
            self.assertEqual(x.source, (55, -25374))
            for flip in (None, "source"):
                z = cross.observe(x, flip=flip)
                b = bit ^ int(flip == "source")
                self.assertEqual(z.mark, bit)
                self.assertEqual(z.transfers, ((1-b, b, b, 1),))
                self.assertEqual(z.states, (3-2*b, b+2, 2*b+1))
                self.assertEqual(z.terminal, (53788, -53630, -53622))


if __name__ == "__main__":
    main()
