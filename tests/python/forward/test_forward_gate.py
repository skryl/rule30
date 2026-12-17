import itertools
import unittest

from research.forward.overview import forward_gate as gate


class Forward(unittest.TestCase):
    def test_complete_tables(self):
        for f, x, y in itertools.product(range(16), range(2), range(2)):
            expected = f >> (2*x+y) & 1
            self.assertEqual(gate.command(f, y) >> x & 1, expected)
            for right in ("0", "001011"):
                samples = list(gate.replay([(f, y)], x, right=right))
                self.assertEqual([s.value for s in samples], [x, expected])
                self.assertEqual(samples[-1].site, -144)
                self.assertEqual(samples[-1].tick, 312)

    def test_physical_layout(self):
        self.assertEqual(len(set(gate.PACKETS)), 4)
        self.assertEqual({len(w) for w in gate.PACKETS}, {456})
        ops = gate.program("100", "76e")
        r = gate.encode(ops, 1)
        self.assertEqual(r.start, -3*456)
        self.assertEqual(r.data[-4:], "1001")
        self.assertEqual(r.data[:456], gate.PACKETS[gate.command(14, 0)])
        self.assertEqual(r.left[::-1], gate.PACKETS[2])
        self.assertEqual([s.value for s in gate.replay([], 1, extra=5)], [1]*6)

    def test_independent_fields(self):
        clear, flip, hold, store = (int(w[::-1], 2) for w in gate.PACKETS)
        a, b = clear ^ flip, clear ^ hold
        self.assertEqual((a & b, clear ^ a ^ b), (0, store))
        self.assertEqual((a.bit_count(), b.bit_count()), (54, 12))
        self.assertEqual(((a & -a).bit_length()-1, a.bit_length()-1), (84, 207))
        self.assertEqual(((b & -b).bit_length()-1, b.bit_length()-1), (294, 315))

    def test_changed_leg(self):
        for leg, x in itertools.product(gate.PATH, range(2)):
            ops = gate.program("111011")
            ordinary = list(gate.replay(ops, x, extra=1))
            changed = list(gate.replay(ops, x, extra=1, flip=(1, leg)))
            self.assertEqual(changed[0], ordinary[0])
            self.assertEqual(changed[1].value, ordinary[1].value)
            self.assertEqual(changed[1].returned, 1-ordinary[1].returned)
            self.assertEqual(changed[2].value, 1-ordinary[2].value)
            self.assertEqual(changed[3].value, 1-ordinary[3].value)
            self.assertEqual(changed[4:], ordinary[4:])
            self.assertTrue(all(sample.right == x for sample in changed))

    def test_scalar_interventions(self):
        # Use shrinking windows in laboratory coordinates, independent of
        # the packed simulation and of the certificate lengths.
        ops = gate.program("1")
        for initial, leg in itertools.product(range(2), gate.PATH):
            seed = gate.encode(ops, initial, right="101011110")
            tick, site = gate.PATH[leg]
            lo = -144 - 312
            row = [seed[i] for i in range(lo, -144 + 312 + 4)]
            for t in range(312):
                if t == tick:
                    row[site-lo] ^= 1
                row = [a ^ (b | c) for a, b, c in zip(row, row[1:], row[2:])]
                lo += 1
            # NAND with 1 inverts the replaced input.
            self.assertEqual(row, [initial, 0, 0, 1])
            result = list(gate.replay(ops, initial, flip=(0, leg), right="101011110"))
            self.assertEqual(result[1].value, row[0])

    def test_reject_invalid(self):
        with self.assertRaises(ValueError):
            gate.program("11", "7")
        with self.assertRaises(ValueError):
            gate.program("01x")
        with self.assertRaises(ValueError):
            list(gate.replay([], flip=(1, "write")))


if __name__ == "__main__":
    unittest.main()
