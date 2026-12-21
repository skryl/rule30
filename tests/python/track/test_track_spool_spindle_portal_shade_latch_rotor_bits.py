from itertools import product
from unittest import TestCase, skipUnless

from research.general.orbits.orbits import EXE
from research.track.spool.spindle_portal_shade_latch_rotor_bits import install, replay
from research.track.spool.spindle_portal_shade_latch_rotor_control import compile_map


class RotorBitsTest(TestCase):
    def test_projection(self):
        code = "APQTR"
        low = install(0, 0, 0, code)
        for x, y, z in product(range(2), repeat=3):
            row = install(x, y, z, code)
            self.assertEqual((row.start, row.left, row.right), (low.start, "0", "0"))
            self.assertTrue(all(a <= b for a, b in zip(low.data, row.data, strict=True)))
            changed = {j for j, (a, b) in enumerate(zip(low.data[::-1], row.data[::-1]))
                       if a != b}
            expected = ({4, 7, 8, 12, 13} if x else set())
            expected.update({9, 10} if y else set())
            expected.update({3, 5, 6} if z else set())
            self.assertEqual(changed, expected)

    @skipUnless(EXE.is_file(), "build orbit_fast for full replays")
    def test_all_inputs_and_maps(self):
        a, b = "36172054", "13737027"
        first, second = compile_map(a), compile_map(b)
        for x, y, z in product(range(2), repeat=3):
            _, states = replay(x, y, z, first+second)
            q = x+2*y+4*z
            self.assertEqual(states[0], q)
            self.assertEqual(states[len(first)], int(a[q]))
            self.assertEqual(states[-1], int(b[int(a[q])]))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            install(2, 0, 0, "")
        with self.assertRaises(ValueError):
            install(0, 1, 0, "B")
