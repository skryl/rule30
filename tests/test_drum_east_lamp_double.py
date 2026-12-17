import itertools
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.drum.east_lamp.drum_east_lamp import PHASES, TURN, packet
from research.drum.east_lamp_double.drum_east_lamp_double import EXTRA, diagnostic, install, program, replay, verify
from research.general.orbits.orbits import EXE
from research.general.recurrent.recurrent import _evolve


class DoubleTests(unittest.TestCase):
    def test_joint_compiler(self):
        self.assertEqual(verify(), 65536)

    def test_extra_pin_routes(self):
        for (gates, low, high), a, b, pin, flip in itertools.product(EXTRA, range(2), range(2),
                                                                 range(2), range(2)):
            z = packet(a, b, pin)
            for q in (high if flip else low)+(TURN,)*325:
                z = _evolve((z << 19) | q, 13) % (1 << 800)
            gate = gates[pin ^ flip]
            target = (gate >> (2*a+b)) & 1
            self.assertEqual(z % (1 << 690), PHASES[2*b+1-target] % (1 << 690))

    def test_invalid_tables(self):
        for low, high in ((-1, 1), (0, 256), (None, 0)):
            with self.assertRaises(ValueError):
                program(low, high)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_literal_sites(self):
        # The second input is physically present even for two identical maps.
        _, _, sites = install("10", ((0xe4, 0xc9), (0x9c, 0x9c)))
        self.assertEqual(sites, {-35626: 1, -73246: 1, -148486: 0, -186106: 0})

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_all_ticks(self):
        result = replay("1", ((0, 0x1e),), a=0, b=1)
        self.assertEqual(result[1:], (84467, 2, ((75887, (1, 1)),)))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_generated_port(self):
        result = diagnostic("10", ((0, 0x1e), (0x9c, 0x9c)), 0, a=0, b=1)
        self.assertEqual(result, ((79092, -35999), ((1, 1), (1, 0)), ((1, 1), (0, 1))))


if __name__ == "__main__":
    unittest.main()
