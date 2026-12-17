import unittest
from itertools import product

from research.double_tape_pent.prime.double_tape_pent_prime import ENTER, Pass, replay
from research.double_tape.remote.double_tape_remote import patch


class PrimeTest(unittest.TestCase):
    def check_arithmetic(self, p, q=0, edit=None):
        record = replay(p, initial=q, edit=edit, left="110", right="1011")
        x = p.x if edit is None else p.x ^ (1 << edit)
        a = q % 2 + q // 2
        if p.divide:
            self.assertEqual(3*record.value+a, x+(record.charge << p.n))
            self.assertEqual(record.value, sum(b.stored << i for i, b in enumerate(record.digits)))
        else:
            self.assertEqual(3*x+a, record.value+(record.charge << p.n))
        self.assertEqual(record.phase == 0, record.charge == 0)
        return record

    def test_all_starting_registers(self):
        for d, x, q in product(range(2), range(2), range(4)):
            p = Pass(x, 1, d)
            self.check_arithmetic(p, q)
            self.check_arithmetic(p, q, 0)

    def test_inverse(self):
        for x, n, g in ((0, 0, 4), (0, 5, 8), (27, 6, 4), (321, 12, 272), (23567, 15, 4)):
            for d in (True, False):
                p = Pass(x, n, d, g)
                record = self.check_arithmetic(p)
                back = self.check_arithmetic(Pass(record.value, n, not d, g))
                self.assertEqual(back.value, x)
                self.assertEqual(record.phase, back.phase)
                if d:
                    self.assertEqual(record.phase == 0, x % 3 == 0)

    def test_every_pair(self):
        p = Pass(441, 10, True, 20)
        natural = self.check_arithmetic(p)
        for i in range(p.n):
            edited = self.check_arithmetic(p, edit=i)
            self.assertNotEqual(edited.phase, 0)
            self.assertEqual(edited.digits[:i], natural.digits[:i])
            ds = []
            for u, v in zip(edited.digits[i:], natural.digits[i:]):
                self.assertNotEqual(u.stored+u.carry, v.stored+v.carry)
                ds.append(u.stored != v.stored)
            self.assertTrue(ds[0])
            self.assertTrue(all(a or b for a, b in zip(ds, ds[1:])))

    def test_all_edits_suppress(self):
        p = Pass(15, 4)
        board = patch([p], ENTER[0])
        self.assertTrue(board.result())
        for pin in p.contacts(station=board.station):
            self.assertFalse(board.result(flip=pin))

    def test_invalid(self):
        for args in ((2, 1), (-1, 2), (0, -1), (1, 2, True, 3), (1, 2, True, 5)):
            with self.assertRaises(ValueError):
                Pass(*args)


if __name__ == "__main__":
    unittest.main()
