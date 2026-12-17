import unittest
from itertools import product

from research.double_tape_pent.radix.double_tape_pent_radix import Pass, PHASE, number, replay
from research.double_tape.remote.double_tape_remote import patch


class RadixTest(unittest.TestCase):
    def test_all_registers_and_directions(self):
        for d, x, q, edit in product(range(2), range(2), range(4), (None, 0)):
            p = Pass(x, d, gap=12)
            result = replay((p,), initial=q, edit=edit, left="0111", right="101")
            self.assertEqual(result.records[0].tick, 6772)
            a, c = q % 2, q // 2
            self.assertEqual(result.value, a ^ c ^ x ^ (edit == 0))
            z = result.value if d else x ^ (edit == 0)
            self.assertEqual(result.register, (z, (a+c+z)//2))

    def test_words(self):
        for d in (False, True):
            p = number(27, 6, d)
            result = replay(p)
            self.assertEqual(3*result.value if d else 3*27,
                             (27 if d else result.value)+(sum(result.register) << 6))
            self.assertEqual(sum(a.saved << i for i, a in enumerate(result.records)),
                             result.value if d else 27)
            self.assertEqual(result.register == (0, 0), d)

    def test_changed_every_pair(self):
        p = number(45, 9)
        natural = replay(p)
        for edit in (0, 2, 5):
            r = replay(p, edit=edit)
            self.assertEqual(natural.records[:edit], r.records[:edit])
            changes = []
            for a, b in zip(natural.records[edit:], r.records[edit:]):
                self.assertNotEqual(a.saved+a.carry, b.saved+b.carry)
                changes.append(a.saved != b.saved)
            self.assertTrue(changes[0])
            self.assertTrue(all(a or b for a, b in zip(changes, changes[1:])))
            self.assertEqual(3*r.value, (45 ^ (1 << edit)) + (sum(r.register) << 9))

    def test_stationary_clear(self):
        p = number(9, 5)
        a, b = replay(p), replay(p, reset=2)
        self.assertEqual(a.records[:2], b.records[:2])
        self.assertEqual(a.value, 3)
        self.assertEqual(b.value, 27)
        self.assertEqual(a.register, (0, 0))
        self.assertEqual(b.register, (1, 1))
        with self.assertRaises(ValueError):
            replay(p, reset=0)

    def test_end_alarm(self):
        p = number(3)
        b = patch(p, PHASE[0])
        self.assertTrue(b.result())
        self.assertFalse(b.result(flip=p[0].contact(0, b.station)))
        self.assertFalse(b.result(flip=(p[0].period, b.station)))

    def test_mixed(self):
        p = tuple(Pass(i % 2, (i//2) % 2, g) for i, g in enumerate((4, 20, 8, 168, 4)))
        r = replay(p)
        self.assertEqual(r.records[-1].tick, sum(op.period for op in p))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            number(7, 2)
        with self.assertRaises(ValueError):
            Pass(2)
        with self.assertRaises(ValueError):
            Pass(0, gap=6)


if __name__ == "__main__":
    unittest.main()
