import unittest

from research.cyclic.scan.cyclic_scan import PIN
from research.cyclic.scan_hub_parity.cyclic_scan_hub_parity import parse, replay, source
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class HubParityTest(unittest.TestCase):
    def test_literal(self):
        for bits in words(8):
            if not bits:
                continue
            literal = "".join(a+"0" for a in bits)+"01"
            d, v = parse(literal)
            self.assertEqual(d+v.pins, bits)
            states = source(literal)
            n = bits.count("1")
            self.assertEqual(states[len(literal)], (0, "0"*n+"10"))
            self.assertEqual(states[len(literal)+n], (n % 2, "10"))
            self.assertEqual(not states[-1][1], n % 2 == 0)

    def test_invalid(self):
        for raw in ("", "0", "01", "1101", "10101", "1000", "100x"):
            with self.assertRaises(ValueError):
                parse(raw)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_actual_phases(self):
        z = replay("10100001")
        self.assertEqual((z.generated, z.phases, z.halts, z.run.first),
                         ("0010", "100", True, 461937))
        z = replay("10101001")
        self.assertEqual((z.generated, z.phases, z.halts, z.run.first),
                         ("00010", "101", False, None))


if __name__ == "__main__":
    unittest.main()
