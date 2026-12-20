from itertools import product
from unittest import TestCase, main, skipUnless

from research.general.lamp_stop import borrow_toggle_chain as lib
from research.general.orbits.orbits import EXE
from research.hidden_tile.restart.hidden_tile_restart import PIN


@skipUnless(EXE.is_file() and PIN.is_file(), "build orbit_fast and hidden_tile_pin")
class Chain(TestCase):
    def test_literal_program(self):
        ref = lib.layout(0, 0)
        initial = {(0, 0): (6, 0, 1), (0, 1): (7, 3, 3),
                   (1, 0): (6, 3, 3), (1, 1): (7, 1, 2)}
        for x, y in product((0, 1), repeat=2):
            row = lib.layout(x, y)
            self.assertEqual((row.start, row.left, row.right),
                             (ref.start, "10", lib.turn.bits(lib.turn.PAD, 20)))
            diff = {i+row.start for i, (a, b) in enumerate(zip(row.data, ref.data, strict=True))
                    if a != b}
            self.assertEqual(diff, {k for k, bit in [(7, y), (8, x)] if bit})
            _, nor, visits, hits = lib.observe(row, 8, script="R")
            self.assertEqual(nor, int(not (x or y)))
            self.assertEqual(hits, (194,) if nor else ())
            self.assertEqual(visits[0][3:], initial[x, y])
            for k, w in enumerate(visits):
                self.assertEqual(w[:3], (157+12288*k, 1-x, 1-nor))

    def test_clocked_path(self):
        _, _, visits = lib.observe(lib.layout(0, 0), 8)
        self.assertEqual([w[3:] for w in visits],
                         [(6, 0, 1), (7, 3, 1), (0, 2, 0), (5, 2, 0), (2, 1, 0),
                          (3, 3, 1), (4, 0, 0), (1, 3, 0), (6, 0, 1)])
        _, _, edited = lib.observe(lib.layout(0, 0), 2, edits=[(1, 4)])
        self.assertEqual(edited[:2], visits[:2])
        self.assertEqual(edited[2][3:5], (4, 0))

    def test_two_stage_control(self):
        for a, b in product((False, True), repeat=2):
            _, nor, (p, q, r) = lib.intervention(command=a, first=b)
            self.assertEqual(nor, 0)
            self.assertEqual(p[3:], (4, 1, 2))
            self.assertEqual(q[3:], (1, 0, 0) if a else (7, 1, 0))
            self.assertEqual(r[3:], (4 if a else 2, 2 if b else 3, 3 if a == b else 0))

    def test_second_lap(self):
        _, _, (p, q, r) = lib.intervention(1, command=True, first=True)
        self.assertEqual(p, (479389, 1, 1, 4, 1, 2))
        self.assertEqual(q[3:], (1, 0, 0))
        self.assertEqual(r[3:], (4, 2, 3))


if __name__ == "__main__":
    main()
