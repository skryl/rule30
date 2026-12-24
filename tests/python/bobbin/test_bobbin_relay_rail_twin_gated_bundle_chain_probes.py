"""External probe timing and independent instruction checks."""

from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_bundle_chain_probes as probes
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_flow import machine


def cm_step(program, pc, x, y):
    if pc >= len(program):
        return pc, x, y
    op = program[pc]
    if op == "incX":
        return pc+1, x+1, y
    if op == "incY":
        return pc+1, x, y+1
    name, j = op
    if name == "decX" and x:
        return j, x-1, y
    if name == "decY" and y:
        return j, x, y-1
    return pc+1, x, y


class ProbeTest(unittest.TestCase):
    def test_all_ops(self):
        for op in ["incX", "incY", ("decX", 0), ("decX", 4), ("decY", 1), ("decY", 12)]:
            for length in range(1, 5):
                program = [op]*length
                table = probes.compile_cm(program)
                self.assertEqual(len(table), 6*(length+1))
                for state in product(range(length+2), range(5), range(5)):
                    i = probes.encode(length, *state)
                    j = probes.encode(length, *cm_step(program, *state))
                    self.assertEqual(i % len(table) == 0, state[0] >= length)
                    self.assertEqual(probes.evaluate(table, i), j)

    def test_example_three(self):
        program = [("decX", 4), "incX", ("decX", 0)]
        table = probes.compile_cm(program)
        i = probes.encode(3, 0, 0, 1)
        j = i
        for _ in range(3):
            self.assertNotEqual(j % len(table), 0)
            j = probes.evaluate(table, j)
        self.assertEqual(j, i)
        v = probes.encode(3, 0, 1, 1)
        self.assertEqual(probes.evaluate(table, v), probes.encode(3, 4, 0, 1))

    def test_table_is_external(self):
        i = probes.encode(3, 0, 0, 0)
        table = probes.compile_cm([("decX", 4), "incX", ("decX", 0)])
        other = probes.compile_cm(["incX"]*3)
        self.assertEqual(machine(len(table), i), machine(len(other), i))
        self.assertNotEqual(probes.evaluate(table, i), probes.evaluate(other, i))

    def test_contacts(self):
        for d, a, i in product((1, 2, 3, 6), (0, 1, 2, 14), range(36)):
            table = tuple((a, r+1) for r in range(d))
            calls, end = probes.witness(table, i, 2)
            p = probes.Port()
            value = i
            for _ in range(2):
                f, v = probes.instruction(calls.__getitem__, p, table)
                self.assertEqual(f.residue, value % d)
                self.assertEqual(v.alarm, value % d == 0)
                self.assertLess(p.tick, f.contact.tick)
                self.assertLess(f.end.tick, v.contact.tick)
                p = v.end
                value = probes.evaluate(table, value)
            self.assertEqual(p, end)

    def test_direct(self):
        table = ((1, 0),)
        row = machine(1, 0)
        self.assertEqual(list(probes.live(row, table, 1)), probes.replay(table, 0, 1)[1])

    def test_changes_table_entry(self):
        # The first quotient moves control from digit zero to digit one.
        _, trace = probes.replay(((1, 0), (1, 2)), 2, 1)
        f, v = trace[0]
        self.assertEqual((f.residue, v.residue), (0, 0))
        self.assertEqual(v.end, probes.Port(359850, -168312))
        self.assertEqual(probes.evaluate(((1, 0), (1, 2)), 2), 1)

    def test_rejections(self):
        with self.assertRaises(ValueError):
            probes.compile_cm([("decY", -1)])
        with self.assertRaises(ValueError):
            probes.step(probes.Port(), 7, -8)
        with self.assertRaises(ValueError):
            probes.trip(lambda p: False, probes.Port(), 1, 1)


if __name__ == "__main__":
    unittest.main()
