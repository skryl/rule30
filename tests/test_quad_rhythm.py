"""Combined remote reads, timing gates and unedited returns."""

from itertools import product
from random import Random
import unittest

from research.general.orbits.orbits import cone, sample
from research.quad.rhythm import quad_rhythm as r
from research.general.rule30.rule30 import Row


class RhythmTests(unittest.TestCase):
    def test_interface(self):
        # Both responses must work with arbitrary (not padded) continuations.
        rng = Random(831)
        for q in range(2):
            for _ in range(3):
                top = r.word(rng.getrandbits(1600), 1600)
                data = r.ADAPTER + r.word(6+q, 3) + top
                row = Row(data)
                windows = [(t, t, 2) for t in range(737)]
                if q:
                    windows.append((737, 737, 20))
                else:
                    windows.extend([(737, 737, 2), (738, 738, 2)])
                values = sample(row, windows)[1]
                self.assertEqual(values[:737],
                                 [r.word(r.RAIL[(12+t) % 46], 2) for t in range(737)])
                self.assertEqual(values[737:], [r.PULSE] if q else ['01', '10'])

    def test_two_independent_cells(self):
        tail = (r.Test('0'), r.Read(12, 1))
        base = (r.Read(400, 0),) + tail
        start, _, _ = r.layout(base)
        reference = r.initial(base, 0)
        for q, b in product(range(2), repeat=2):
            ops = (r.Read(400, b),) + tail
            x = r.initial(ops, q)
            self.assertEqual((x.start, x.left, x.right),
                             (reference.start, reference.left, '0'))
            changed = {x.start+i for i, (a, v) in
                       enumerate(zip(reference.data, x.data, strict=True)) if a != v}
            self.assertEqual(changed, {j for j, z in ((start, q), (start-400, b)) if z})
            self.assertEqual(r.replay(ops, q)[1], q ^ b)
            self.assertEqual(r.replay(ops, q, replace=0)[1], 1 ^ q ^ b)

    def test_later_datum_and_timing(self):
        ops = r.program('z0 240=1 4=0')
        self.assertEqual(r.replay(ops, 1, copies=8)[1], 1)
        self.assertEqual(r.replay(ops, 1, replace=0)[1], 0)
        self.assertEqual(r.replay(ops, 1, replace=1)[1], 0)
        self.assertEqual(r.replay(ops, 1, replace=2)[1], 0)
        self.assertEqual(r.replay(r.program('z11 4=1'), 0)[1], 1)

    def test_periodic_exteriors(self):
        programs = [(), r.program('4=0'), r.program('16=1 z')]
        for ops in programs:
            x = r.initial(ops, 0)
            self.assertEqual(x.right, '0')
            self.assertEqual(x.start+len(x.data), r.layout(ops)[0]+20)
            p = r.courier.PERIOD
            k = min(x.start, -3*p)
            self.assertEqual(cone(x, k-p, k),
                             ''.join(r.courier.road(35)[(-i-1) % p] for i in range(k-p, k)))
            r.replay(ops, 0)

    def test_reject_invalid_input(self):
        for code in ('0=1', '7=1', '4=2', 'z0021'):
            with self.assertRaises(ValueError):
                r.program(code)
        with self.assertRaises(ValueError):
            r.replay(r.program('z'), 0, replace=0)


if __name__ == '__main__':
    unittest.main()
