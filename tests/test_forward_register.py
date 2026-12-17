"""Register returns, independent preparation, port logic and joined orbits."""
from itertools import product
import unittest

from research.forward.quarter.forward_quarter import bit
from research.forward.register.forward_register import Board, Port, assign, sweep
from research.general.orbits.orbits import EXE
from research.general.ring_scan.ring_scan import bits, direct


class ForwardRegister(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.left = Board()
        cls.right = Board(index=5, width=3)

    def test_two_truth_tables(self):
        a, b = self.left, self.right
        self.assertEqual(a.markers, (46, 47, 49))
        self.assertEqual(b.markers, (49, 51, 53))
        self.assertEqual((a.check_table(), b.check_table()), (128, 32))
        self.assertEqual(a.table(a.tests), (0, 0, 0, 1))
        self.assertEqual(b.table(b.tests), (1, 0, 0, 0))
        self.assertEqual(a.tick(), (0, (0, 1, 1, 1)))
        self.assertEqual(b.tick(), (2, (0, 1, 1, 1)))

    def test_conditional_permutations(self):
        for b in (self.left, self.right):
            for v in range(4):
                outputs = []
                for w in range(1 << b.width):
                    obs, z = b.operation(b.plant(v, w))
                    self.assertEqual((obs.inputs, obs.old), (v, w & 1))
                    self.assertEqual(obs.answer ^ obs.old, b.table(b.tests)[v])
                    self.assertEqual(obs.payload, z >> b.u)
                    for i, previous in enumerate(outputs):
                        self.assertEqual((w ^ i) & -(w ^ i),
                                         (obs.payload ^ previous) & -(obs.payload ^ previous))
                    outputs.append(obs.payload)
                self.assertEqual(sorted(outputs), list(range(1 << b.width)))

    def test_two_sweeps(self):
        for b in (self.left, self.right):
            y = b.loads[0]
            seen, outcomes = set(), set()
            for k in range(32):
                v, y = b.operation(y)
                seen.add((v.inputs, v.old))
                if v.ports:
                    (x, p, z), = v.ports
                    self.assertEqual(x, v.answer)
                    self.assertEqual(z, p.after(x))
                    outcomes.add((p.side, x | p.aux))
            self.assertEqual(seen, set(product(range(4), range(2))))
            if b.count:
                self.assertEqual(outcomes, set(product(range(2), repeat=2)))

    def test_program(self):
        b = self.left
        for k in range(16):
            p = Port(*bits(k, 4))
            v, x = k % 4, k >> 3
            seed = b.program(v, x, [p])
            visit, y = b.operation(seed)
            self.assertEqual((visit.inputs, visit.old), (v, x))
            self.assertEqual(visit.ports, ((visit.answer, p, p.after(visit.answer)),))
            again, _ = b.operation(y)
            self.assertEqual(again.old, visit.answer)

    def test_all_ports(self):
        for x, a, q, d, e in product(range(2), repeat=5):
            p = Port(a, q, d, e)
            row = ((x | (p.raw << 1)) << 3) | 7
            self.assertEqual(sweep(row, 3, 1), ((x, p, p.after(x)),))

    def test_long_program(self):
        ports = [Port(*bits((5*i+3) % 16, 4)) for i in range(32)]
        for x in range(2):
            y = assign(0x51 | (x << 8), 8, 8+4*len(ports)+1, ports)
            self.assertEqual(y % 512, 0x51 | (x << 8))
            for (source, port, after), expected in zip(sweep(y, 8, len(ports)), ports):
                self.assertEqual((source, port, after), (x, expected, expected.after(x)))
                x = after[0]

    def test_joined(self):
        a, b = self.left, self.right
        for r in range(4):
            z = a.seed
            last = 0
            values = set()
            for k in range(10):
                t, s = a.link(b, r, k)
                self.assertGreater(s, t+a.gap+b.p)
                z = direct(z, b.size, t-last)
                last = t
                actual = direct(z, b.size, s-t)
                edited = direct(z ^ (1 << a.u), b.size, s-t)
                self.assertEqual(bit(z, a.u), k % 2)
                self.assertEqual(bit(z, a.u), bit(actual, a.u))
                self.assertNotEqual(bit(z, a.u), bit(edited, a.u))
                obs, _ = b.operation(actual)
                values.add((obs.inputs, obs.old))
            self.assertEqual(len(values), 8)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for physical comparisons")
    def test_native(self):
        self.left.native(self.left.program(3, 0, [Port(0, 1, 0, 1)]))
        self.right.native(self.right.loads[0])

    def test_invalid(self):
        b = self.left
        with self.assertRaises(ValueError):
            Board(gap=9)
        with self.assertRaises(ValueError):
            b.program(1, 1, [Port(0, 0, 1, 1)]*2)
        with self.assertRaises(ValueError):
            b.operation(0)
        with self.assertRaises(ValueError):
            b.link(b, 0, 0)


if __name__ == "__main__":
    unittest.main()
