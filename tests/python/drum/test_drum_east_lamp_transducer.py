import itertools
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.drum.east_lamp.drum_east_lamp import PHASES, TURN, packet
from research.drum.east_lamp_transducer.drum_east_lamp_transducer import (MARKER, RESTRICT, RESTRICT_FLIP, diagnostic, install,
                                       program, read, recipes, replay, verify)
from research.general.orbits.orbits import EXE
from research.general.recurrent.recurrent import _evolve


class TransducerTests(unittest.TestCase):
    def test_every_transition(self):
        self.assertEqual(verify(), (256, 65536))
        self.assertEqual(max(sum(x >= 16 for x in code) for code in recipes()), 2)
        self.assertTrue(all(6 not in code for code in recipes()))

    def test_mixed_rank(self):
        for a, b, d, f in itertools.product(range(2), repeat=4):
            # The same route consumes both physical pin values.
            z = packet(a, b, d ^ f)
            for q in (RESTRICT_FLIP if f else RESTRICT)+(TURN,)*325:
                z = _evolve((z << 19) | q, 13) % (1 << 800)
            target = a if d == 0 else a & b
            self.assertEqual(z % (1 << 690), PHASES[2*b+1-target] % (1 << 690))

    def test_marker(self):
        self.assertIsNone(read("0"*120))
        for a, b in itertools.product(range(2), repeat=2):
            bits = MARKER + "0"*69 + str(a) + "0000" + str(b)
            self.assertEqual(read(bits), (a, b))
            self.assertIsNone(read(str(1-int(bits[0]))+bits[1:]))

    def test_inputs(self):
        for low, high in ((-1, 3), (256, 0), (0, None)):
            with self.assertRaises(ValueError):
                program(low, high)
        with self.assertRaises(ValueError):
            read("01")
        with self.assertRaises(ValueError):
            install("01", ((0, 3),))
        with self.assertRaises(ValueError):
            diagnostic("0", ((1, 1),), 0)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_all_ticks(self):
        # Increment 2 to 3. The zero branch would instead reset to zero.
        result = replay("1", ((0, 0x1e),), a=0, b=1)
        self.assertEqual(result[1:], (196007, 6, ((187427, (1, 1)),)))


if __name__ == "__main__":
    unittest.main()
