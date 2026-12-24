from itertools import product
from unittest import TestCase, skipUnless

from research.general.grid_revisit.grid_revisit_clock_rail_counter import PIN
from research.general.orbits.orbits import EXE
from research.track.spool.spindle_portal_shade_latch_rotor_nand import (
    CODES, Choice, alarm, bare, closed, gates, hold, install, recovered, replay, stored,
)


class NandTest(TestCase):
    def test_patch(self):
        for a, m in product(range(2), range(3)):
            rows = [hold(a, m, c) for c in (0, 1)]
            self.assertEqual((rows[0].left, rows[1].left), ("0111", "0111"))
            self.assertEqual([i for i in range(-52, 1) if rows[0][i] != rows[1][i]], [-40])
            for c in (0, 1):
                self.assertEqual(rows[c][-40], c)
                marker = CODES[1][1+a*c]
                self.assertEqual(stored(a, m, c, 12)[1], (marker,)*13)
                self.assertEqual(recovered(a, m, c)[1], (marker, CODES[1-a*c][0]))

    def test_generated_return(self):
        for a, x, y, z in product(range(2), repeat=4):
            controls = (x, y, z)
            row = bare(a, controls)
            self.assertEqual(len(row.data), 3+286*3)
            _, reads, final = gates(a, controls)
            for c, r in zip(controls, reads, strict=True):
                self.assertEqual((r.incoming, r.pin), (a, c))
                self.assertEqual(r.phase_word, CODES[a][2*(1-a)])
                self.assertEqual(r.marker_word, CODES[1][1+a*c])
                a = 1-a*c
                self.assertEqual(r.outgoing, a)
            self.assertEqual(final, str(a))

    def test_pin_diagnostic(self):
        normal = gates(1, (1, 1, 1))[1]
        trial = gates(1, (1, 1, 1), flip=0)[1]
        self.assertEqual(normal[0].pin, trial[0].pin)
        self.assertEqual([r.outgoing for r in normal], [0, 1, 0])
        self.assertEqual([r.outgoing for r in trial], [1, 0, 1])
        self.assertEqual(gates(1, ())[2], "1")

    def test_quota(self):
        commands = (Choice(1, 3, 0), Choice(1, 2, 0))
        x, y = (install(a, commands) for a in range(2))
        self.assertEqual((x.tick, x.ray), (2869, 4241))
        self.assertEqual((x.row.left, x.row.right), (y.row.left, "0"))
        self.assertEqual(len(x.row.left), 713)
        self.assertEqual(len(x.row.data), x.ray+713*((x.tick+119)//120))
        self.assertEqual([j for j in range(x.row.start, 1) if x.row[j] != y.row[j]], [-2])
        for machine, amounts, final in ((x, [3, 0], 0), (y, [0, 2], 4)):
            _, reads, k = replay(machine, 4)
            self.assertEqual(([r.amount for r in reads], k), (amounts, final))
        _, trial, k = replay(y, 4, flip=0)
        self.assertEqual(([r.amount for r in trial], k), ([3, 0], 0))

    def test_unselected_nonzero_and_empty(self):
        self.assertEqual(replay(install(0, []), 3)[2], 0)
        self.assertEqual(replay(install(1, []), 3)[2], 3)
        _, reads, k = replay(install(1, [Choice(1, 1, 2), Choice(0, 0, 1)]), 2)
        self.assertEqual(([r.amount for r in reads], k), ([2, 0], 0))

    @skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_stationary(self):
        for a in (0, 1):
            m = install(a, [Choice(1, 1, 0)])
            row, end = closed(m)
            self.assertEqual((row.left, row.right), ("01", "0"))
            _, hit, through = alarm(m)
            self.assertEqual(through, 141934)
            self.assertEqual(hit, end-1913 if a else None)

    def test_errors(self):
        with self.assertRaises(ValueError):
            Choice(0, -1, 3)
        with self.assertRaises(ValueError):
            bare(0, [2])
        with self.assertRaises(ValueError):
            gates(0, [1], flip=1)
        with self.assertRaises(ValueError):
            stored(0, 0, 1, -1)
