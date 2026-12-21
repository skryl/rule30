import unittest

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_cycle as cycle


class CycleTest(unittest.TestCase):
    def test_one_seed(self):
        for k, r in enumerate((1, 3, 4, 6, 7, 12)):
            c = cycle.discover(185, k)
            self.assertEqual((c.ray, c.size, c.duration), (r, 2 << k, (2 << k)+1))
            self.assertEqual(len(cycle.replay(c)[1]), c.size+1)

    def test_free_operand(self):
        c = cycle.discover(7, 2)
        for i in range(c.size):
            for data in (0, 1, 3, 12091):
                _, regs = cycle.replay(c, phase=i, data=data, commands=25)
                self.assertEqual(regs[0], data)

    def test_every_pair(self):
        c = cycle.discover(31, 3)
        for i in range(c.size):
            for j in range(i):
                data, site = cycle.witness(c, i, j)
                self.assertLess(data.bit_length(), 2*c.duration+1)
                self.assertLess(site, 2*c.duration)

    def test_literal(self):
        c = cycle.discover(185, 3)
        for i in range(c.size):
            x, y = cycle.opposite(c, i)
            self.assertNotEqual(x, y)
            for a in (0, 1):
                for b in (0, 1):
                    v = cycle.controlled(c, i, a, b, extra=31)
                    self.assertEqual(v, b ^ (x & (1-a)))

    def test_python(self):
        c = cycle.discover(185, 2)
        self.assertEqual(c, cycle.discover(185, 2, backend="python"))
        self.assertEqual(cycle.replay(c)[1], cycle.replay(c, backend="python")[1])

    def test_bounds(self):
        with self.assertRaises(ValueError):
            cycle.discover(0, 3)
        with self.assertRaises(ValueError):
            cycle.discover(17, -1)
        c = cycle.discover(11, 2)
        with self.assertRaises(ValueError):
            cycle.witness(c, 0, c.size)
        with self.assertRaises(ValueError):
            cycle.replay(c, data=8, width=3)
        with self.assertRaises(ValueError):
            cycle.controlled(c, 0, 2, 0)
