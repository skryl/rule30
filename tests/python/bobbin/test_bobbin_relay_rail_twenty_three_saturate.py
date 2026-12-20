from itertools import product
from random import Random
from unittest import TestCase

from research.bobbin.relay.bobbin_relay_rail_twenty_three_saturate import (
    BEAT, PLATE, Visit, arithmetic, execute, install, observe, run,
)


class TestSaturate(TestCase):
    def test_literally_loaded(self):
        self.assertEqual((len(PLATE), len(BEAT)), (292, 20))
        for i, q in product((0, 1, 27), range(4)):
            a, b = install(i, q, 0), install(i, q, 1)
            self.assertEqual((len(a.data), a.left, a.right), (313+20*i, "0", "0"))
            self.assertEqual((b.start, b.left, b.right), (a.start, a.left, a.right))
            self.assertEqual(int(a.data, 2) ^ int(b.data, 2), 1 << (312+20*i))
            self.assertEqual(a.data[5:-16][::-1], BEAT*i + PLATE)

    def test_countdown(self):
        for i, q, b in product((0, 1, 2, 3, 4, 13, 25), range(4), (0, 1)):
            _, r = run(i, q, b)
            self.assertEqual(r.visits, [
                Visit(204+12*j, (q-1-j) % 4, b, int(i == j),
                      "00" if i == j else "11" if i == j+1 else "01")
                for j in range(i+1)
            ])
            self.assertEqual((r.tick, r.site, r.value),
                             (216+12*i, -96-8*i, b ^ int(i % 4 == (q+2) % 4)))
            _, changed = run(i, q, b, trial=True)
            self.assertEqual(r.value ^ changed.value, 1)
            self.assertEqual(changed.visits[:-1], r.visits[:-1])

    def test_geometry(self):
        for i in (0, 1, 8, 15, 32):
            row = install(i, 3, 0, west="101001010111")
            _, r = observe(row, 308+20*i, 40)
            self.assertEqual(r, run(i, 3, 0)[1])
            self.assertEqual(len(r.visits), i+1)
            if i:
                with self.assertRaises(ValueError):
                    observe(row, 308+20*i, i)

    def test_generated_count(self):
        rng = Random(204)
        for k in (0, 1, 5, 12, 25, 60):
            for c in (0, 1):
                i, carry = 0, c
                ops = []
                for _ in range(k):
                    a, b = rng.randrange(2), rng.randrange(2)
                    op = rng.choice("++.-" if i else "+.")
                    carry, z = divmod(a+b+carry, 2)
                    i += {"+": z, "-": -z, ".": 0}[op]
                    ops.append(f"{a}{b}{op}")
                q, bit = rng.randrange(4), rng.randrange(2)
                row = arithmetic(ops, q, bit, c)
                other = arithmetic(ops, q, 1-bit, c)
                self.assertEqual(int(row.data, 2) ^ int(other.data, 2), 1 << (312+800*k))
                _, r = execute(ops, q, bit, c)
                self.assertEqual(len(r.visits), i+1)
                self.assertEqual((r.tick, r.site), (540*k+216+12*i, -96-260*k+12*i))
                self.assertEqual(r.value, bit ^ int((k+i) % 4 == (q+2) % 4))
                self.assertEqual([p.phase for p in r.visits],
                                 [(q-k-1-j) % 4 for j in range(i+1)])
                self.assertEqual([p.data for p in r.visits], [bit]*(i+1))
                self.assertEqual(execute(ops, q, bit, c, trial=True)[1].value, 1-r.value)
                self.assertEqual(execute(ops, q, bit, c, west="1100101")[1], r)

    def test_scalar(self):
        for flip in (False, True):
            self.assertEqual(run(7, 1, 1, trial=flip)[1],
                             run(7, 1, 1, trial=flip, backend="python")[1])

    def test_invalid(self):
        for p in ((-1, 1, 0), (0, 4, 1), (7, 2, 2)):
            with self.assertRaises(ValueError):
                install(*p)
        with self.assertRaises(ValueError):
            install(0, 0, 0, west="")
