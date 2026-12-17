import os
import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.double_tape_pent.radix_triple.double_tape_pent_radix_triple import (
    ISSUE, KEY, PINS, POP, TAG, Op, contact, controls, replay, tag,
)
from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, SENSOR, VERTICAL, positions
from research.general.orbits.orbits import EXE, sample


full = unittest.skipUnless(os.getenv("RADIX_TRIPLE_FULL") == "1", "set RADIX_TRIPLE_FULL=1")


class TripleTests(unittest.TestCase):
    def test_operands_only(self):
        for table in range(16):
            for mix in (True, False):
                default = controls(Op(mix, table))
                self.assertEqual(len(default), 551)
                for ds in product((0, 1), repeat=3):
                    body = controls(Op(mix, table, *ds))
                    self.assertEqual([(i, a ^ b) for i, (a, b) in enumerate(zip(default, body))
                                      if a != b], [(73+157*j, 1 << 14) for j, d in enumerate(ds) if d])

    def test_validation(self):
        for fields in ((0, 16), (0, -1), (2, 0), (1, 1, 0, 2), (True, 4.0)):
            with self.assertRaises(ValueError):
                Op(*fields)
        for source, program, edits in (("1", TAG, ()), ("100", (), ()), ("010", ("0",), ()),
                                       ("000", TAG, ((0, 9),)), ("100", TAG, ((3, 1),))):
            with self.assertRaises(ValueError):
                replay(source, program, flips=edits)
        with self.assertRaises(ValueError):
            tag("01", 4)


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
class TripleReplayTests(unittest.TestCase):
    def test_all_packets(self):
        for op in (ISSUE, POP, Op(1, 6, 1, 0, 1), Op(0, 9, 0, 1, 1)):
            for n in range(8):
                start = f"{n:03b}"
                a, b, c = map(int, start)
                u, v, w = int(op.u), int(op.v), int(op.w)
                x, y = (op.mix & a) ^ b ^ u, c ^ v
                z = op.output(x, y) ^ w
                result = replay(start, (op,), right="001011")
                self.assertEqual(result.packets, (start, f"{x}{y}{z}"))
                self.assertEqual(result.pins, (start+f"{u}{x}{v}{y}{w}{z}",))

    def test_carry(self):
        for a, b in product((0, 1), repeat=2):
            edits = [(0, j) for j, high in ((4, not a), (6, b)) if high]
            r = tag("1", 4, flips=edits)
            c = a & (1-b)
            self.assertEqual(r.packets, ("100", f"{a}{b}{c}", f"{b}{c}0", f"{c}00", f"{c}0{c}"))
            self.assertEqual([r.commands[k][3-k] for k in range(1, 4)], [KEY[c]]*3)

    @full
    def test_every_table(self):
        for table in range(16):
            for a, b in product((0, 1), repeat=2):
                edits = [(0, j) for j, high in ((4, not a), (6, b)) if high]
                result = replay("100", (Op(True, table),), flips=edits)
                c = (table >> (2*a+b)) & 1
                self.assertEqual(result.packets[1], f"{a}{b}{c}")

    @full
    def test_three_independent(self):
        for a, b, c in product((0, 1), repeat=3):
            # First set operand pulses, then test forcing just the writes.
            for pins in ((3, 5, 7), (4, 6, 8)):
                edits = [(0, j) for j, high in zip(pins, (1-a, b, c ^ (a & (1-b)))) if high]
                result = replay("100", TAG[:2], flips=edits)
                self.assertEqual(result.packets[1], f"{a}{b}{c}")
                self.assertEqual(result.commands[1], (KEY[a], KEY[b], KEY[c]))

    @full
    def test_tag(self):
        for tape, at in (("1", 8), ("001", 3), ("011", 3), ("", 0)):
            result = tag(tape, 7, scan=True)
            self.assertEqual(result.starts, tuple(ANCHOR+PERIOD*j for j in range(at, 7)))
        self.assertEqual(tag("1", 7).packets, ("100", "101", "010")*2+("100", "101"))

    @full
    def test_one_site(self):
        turns = 4
        for pin, k in ((0, 1), (3, 1), (4, 1), (5, 3), (6, 3), (7, 2), (8, 2)):
            t, site = PINS[pin]
            quiet, active = contact(turns, pin)
            self.assertEqual([quiet.start+j for j, (a, b) in enumerate(zip(quiet.data, active.data))
                              if a != b], [site])
            for row, start in ((quiet, turns), (active, k)):
                _, column = sample(row, ((j, SENSOR, 1) for j in range(PERIOD*turns-t)))
                self.assertEqual(tuple(positions("".join(column), VERTICAL)),
                                 tuple(ANCHOR+PERIOD*j-t for j in range(start, turns)))


if __name__ == "__main__":
    unittest.main()
