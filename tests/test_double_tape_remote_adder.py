"""Arbitrary word addition and signed comparison with a live high-output edit."""
import itertools
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_tape.remote_adder.double_tape_remote_adder import add, block, column, difference, train
from research.general.orbits.orbits import EXE
from research.general.packets.relay import evolve
from research.two_feedback.five.two_feedback_five import PACKETS


class Local(unittest.TestCase):
    def test_column(self):
        for a, b, c, edit in itertools.product(range(2), repeat=4):
            for upper in range(256):
                x = PACKETS[3-c] | upper << 8
                for i, value in enumerate(column(a, b)):
                    x = (x << 19) | value
                    if i == 2:
                        self.assertEqual(x >> 18 & 1, 1-a)
                        self.assertEqual(evolve(x, 5) >> 18 & 1, a ^ c)
                    if i == 6:
                        self.assertEqual(x >> 18 & 1, b)
                        z = evolve(x, 4)
                        self.assertEqual(z >> 18 & 1, a ^ c ^ b)
                        x = evolve(z ^ (edit << 18), 9)
                    else:
                        x = evolve(x, 13)
                carry = ((a+b+c) >> 1) ^ edit
                self.assertEqual(x & 255, PACKETS[3-carry])

    def test_fields(self):
        for a, b in itertools.product(range(2), repeat=2):
            changes = [x ^ y for x, y in zip(column(0, 0), column(a, b))]
            self.assertEqual(changes, [0, 0, a << 18, 0, 0, 0, b << 18, 0, 0, 0])
        self.assertEqual(block(1, 3, 9, 317).period, 3209+11*317+9*730)
        with self.assertRaises(ValueError):
            block(4, 2, 2)
        with self.assertRaises(ValueError):
            add(0, 1, carry=2)
        with self.assertRaises(ValueError):
            difference(1, 4, width=2)
        with self.assertRaises(ValueError):
            train([])


@unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_wide(self):
        for x, y, n, k, c in ((0, 0, 0, 0, 1), (2, 7, 3, 0, 0),
                              (10, 20, 7, 515, 1), (32767, 1, 15, 1, 0)):
            p, r, flip = add(x, y, width=n, gap=k, carry=c)
            self.assertIsNone(flip)
            self.assertEqual((r.x, r.y), (x, y))
            self.assertEqual(r.output, (x+y+c) % (1 << n))
            self.assertEqual(r.raw_sum, r.output)
            self.assertEqual(r.overflow, (x+y+c) >> n)
            self.assertEqual(p.result(), r.overflow)
            self.assertEqual(p.duration, 3209+11*k+730*n)

    def test_comparison(self):
        for x, y in ((0, 0), (5, 3), (2, 4), (6, 6)):
            for strict in (False, True):
                p, r, _ = difference(x, y, width=3, strict=strict)
                self.assertEqual(r.output, (x-y-strict) % 8)
                self.assertEqual(p.result(), x > y if strict else x >= y)

    def test_sum_intervention(self):
        for x, y in ((8, 7), (0, 13)):
            p, ref, _ = add(x, y, gap=3, width=4)
            for i in range(4):
                q, r, pin = add(x, y, gap=3, width=4, edit=i)
                self.assertEqual(p.row, q.row)
                self.assertEqual(pin, (151+130*i, p.station-66-60*i))
                self.assertEqual(r.carries[i+1], 1-ref.carries[i+1])
                self.assertEqual((r.output ^ ref.output) >> i & 1, 1)
                diff = (x ^ y) >> (i+1) == (1 << (3-i))-1
                self.assertEqual(p.result(flip=pin), bool(ref.overflow) ^ diff)

    def test_reuse(self):
        blocks = [(1, 2, 2, 3), (12, 3, 4, 37), (9, 10, 4, 7)]
        for edit in (None, (0, 0), (0, 1)):
            p, rows, change = train(blocks, edit=edit)
            a, b, c = rows
            self.assertEqual(a.output >> 1, b.command)
            self.assertEqual(b.output >> 3, c.command)
            self.assertEqual(c.output, (19+1-c.command) % 16)
            self.assertEqual(p.result(flip=change), c.overflow)

    def test_first(self):
        p, r, _ = add(1, 1)
        self.assertEqual((r.output, p.date, p.first()), (0, 827297, 827297))
        self.assertIsNone(p.first(flip=(148, p.station-63)))


if __name__ == "__main__":
    unittest.main()
