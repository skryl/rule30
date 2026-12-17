import itertools
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.drum.east_lamp_logic.drum_east_lamp_logic import check, evaluate, pair_programs, plan
from research.general.orbits.orbits import EXE


class LampLogicTests(unittest.TestCase):
    def test_every_state_map(self):
        programs = pair_programs()
        self.assertEqual(len(programs), 256)
        for u, v in itertools.product(range(16), repeat=2):
            code = programs[u, v]
            self.assertEqual(len(code), 3)
            for i in range(4):
                a, b = divmod(i, 2)
                for gate in code:
                    a, b = b, (gate >> (2*a+b)) & 1
                self.assertEqual((a, b), ((u >> i) & 1, (v >> i) & 1))

    def test_every_three_input_table(self):
        for table, a, b, c in itertools.product(range(256), range(2), range(2), range(2)):
            u, v = a, b
            for gate in plan(table):
                u, v = v, (gate >> (2*u+v)) & 1
            self.assertEqual(u ^ (v & c), evaluate(table, a, b, c))
            self.assertEqual(v, evaluate(table, a, b, 0) ^ evaluate(table, a, b, 1))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_majority(self):
        for a, b, c in itertools.product(range(2), repeat=3):
            _, code, lamps, ports, pair = check(0xe8, a, b, c, right="101")
            self.assertEqual(code, "644"+"UV"[c])
            self.assertEqual(pair, (a ^ b, int(a+b+c >= 2)))
            self.assertEqual(lamps[5], ports[3])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast preload_fast")
    def test_separate_inputs(self):
        for lamp, pin in itertools.product(range(2), repeat=2):
            _, _, lamps, ports, pair = check(0x96, 1, 0, 1, (1, 0, 1, 0), lamp=lamp, pin=pin)
            self.assertEqual(pair, (1, lamp ^ pin))
            self.assertEqual(lamps[5], ports[3])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            plan(256)
        with self.assertRaises(ValueError):
            check(0, 0, 0, 2)
        with self.assertRaises(ValueError):
            check(0, 0, 0, 0, (0,))


if __name__ == "__main__":
    unittest.main()
