import unittest
from itertools import product

from research.general.orbits.orbits import sample
from research.penta_toll_swift.wake_adder.penta_toll_swift_wake_adder import origin, seed
from research.penta_toll_swift.wake_count.penta_toll_swift_wake_count import ports, replay, signal


class WakeCountTests(unittest.TestCase):
    def test_countdown(self):
        for n, b, c in product((0, 1, 21), range(2), range(2)):
            r = replay(n, b, c)
            self.assertEqual(r.first, 748+40*n+5*(b+2*c))
            self.assertEqual(len(r.turns), 31+8*n)
            for m, step in enumerate(r.turns):
                self.assertEqual(step.old, (b+2*c-m) % 4)
                self.assertEqual(step.new, (step.old-1) % 4)
                self.assertEqual(step.flag, step.new == 0)
                self.assertEqual(step.written, (step.old & 1) ^ (step.old >> 1))
                self.assertEqual(step.emitted, step.new >> 1)

    def test_every_earlier_result(self):
        for b, c in product(range(2), repeat=2):
            reference = replay(0, b, c)
            for m in range(27):
                r = replay(0, b, c, change=m)
                self.assertEqual(r.edit, ((611+5*m, 151-5*m),))
                self.assertEqual(r.first-reference.first, 10 if c == 0 else -10)
                self.assertEqual(r.ports, reference.ports)
                self.assertEqual(r.turns[:m], reference.turns[:m])
                self.assertNotEqual(r.turns[m].written, reference.turns[m].written)
                for t, ref in zip(r.turns[m+1:], reference.turns[m+1:]):
                    self.assertEqual(t.old, ref.old ^ 2)
                    self.assertEqual(t.new, ref.new ^ 2)

    def test_independent_cones(self):
        for n, b, c in product((0, 3), range(2), range(2)):
            for m in (None, 0, 26+8*n):
                result = replay(n, b, c, change=m)
                end = 763+40*n
                raw = sample(seed(b, c, origin(n)), [(t, -35, 53) for t in range(end+1)],
                             "python", flips=result.edit)[1]
                self.assertEqual([(t, j) for t, row in enumerate(raw) for j in ports(row)],
                                 list(result.ports))
                self.assertEqual([t for t, row in enumerate(raw) if signal(row)], [result.first])

    def test_zero_flag_is_required(self):
        for i in (-20, -25, -30, -35):
            row = list("0"*53)
            row[i+35:i+42] = "1101110"
            self.assertFalse(signal(''.join(row)))
            row[i+72] = '1'
            self.assertTrue(signal(''.join(row)))
            row[i+36] = '0'
            self.assertFalse(signal(''.join(row)))

    def test_invalid(self):
        for m in (-1, 27):
            with self.assertRaises(ValueError):
                replay(0, 1, 1, change=m)


if __name__ == "__main__":
    unittest.main()
