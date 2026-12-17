import unittest
from itertools import product

from research.forward_loom.octet_gates.forward_loom_octet_gates import contact, program, replay


class OctetGateTests(unittest.TestCase):
    def test_all_cases_one_orbit(self):
        ops = tuple(product(range(16), range(2), range(2)))
        _, trace = replay(ops, right="110010")
        self.assertEqual(len(trace), 64)
        for i, g in enumerate(trace):
            self.assertEqual(g.site, -26-48*i)
            self.assertEqual((g.opcode, g.a, g.f), ops[i])
            self.assertEqual(g.answer, g.opcode >> (2*g.a+g.f) & 1)

    def test_nand_wires(self):
        for a, f, u, v in product(range(2), repeat=4):
            _, values = contact(a, f, u=u, v=v)
            self.assertEqual(values, (u, v, 1-u*v))
        self.assertEqual(contact(1, 1, backend="python")[1], (1, 1, 0))

    def test_invalid(self):
        for ops in ([], [(16, 0, 0)], [(1, 0, 2)]):
            with self.assertRaises(ValueError):
                program(ops)
        with self.assertRaises(ValueError):
            contact(0, 0, u=3)


if __name__ == "__main__":
    unittest.main()
