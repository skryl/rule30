import random
import unittest
from itertools import product

from research.general.dual import dual
from research.forward.array import forward_array as array
from research.general.ring_scan.ring_scan import bits, direct, pack, passes


class ForwardArray(unittest.TestCase):
    def test_automatic(self):
        z = list(array.gates(1, extra=12))
        self.assertEqual([r.pair for r in z], [1, 3, 2]*4)
        self.assertEqual([r.selector for r in z], [1, 0, 1]*4)
        self.assertEqual([r.high for r in z], [1, 0, 1]*4)
        self.assertTrue(all(r.pair == 0 for r in array.gates(0)))
        for s in range(4):
            x = list(array.gates(s))
            for r, t in zip(x, x[1:]):
                self.assertEqual(t.selector, r.computed)
                self.assertEqual(t.pair, r.output)
                self.assertEqual(r.output, dual.action(array.ROTATE, r.pair))

    def test_every_selected_gate(self):
        for s, c in product(range(4), range(2)):
            x = array.gate_seed(s, [c], 110)
            self.assertEqual(dual.ports(x, 0), s)
            self.assertEqual(x[14], c)
            a, b = s & 1, s >> 1
            self.assertEqual(array.decide(s, c), (a | b) ^ (1-c))
            for q in product(range(3), repeat=3):
                u, _ = dual.block(q, x[:40])
                _, y = dual.block(q[:2], x[:40])
                high = (a | b) ^ (1-c)
                shifted = high ^ b
                self.assertEqual(u, dual.CURRENT[dual.pair(shifted, b)])
                self.assertEqual(y[30:35], (1-shifted, 0, high, high, shifted))

    def test_selector_return(self):
        for s, c in product(range(4), range(2)):
            x = array.gate_seed(s, [c], 40)
            for q in range(3):
                _, y = dual.block((q,), x)
                self.assertEqual(y[14], array.decide(s, c))
                for v in (0, 1):
                    z = array.cell(y, 14, v)
                    self.assertEqual(direct(pack(z), 40, 1) >> 14 & 1, array.decide(s, v))

    def test_simultaneous_selectors(self):
        # Arbitrary gaps test synchronization of each individual record.
        # The simultaneous return at the sparse times is proved in Lean.
        rng = random.Random(1204)
        before = []
        bases = []
        inputs = [rng.randrange(4) for _ in range(10)]
        for s in inputs:
            before.extend(bits(rng.getrandbits(50), rng.randrange(50)))
            bases.append(len(before))
            before.extend(array.origin(s, 110))
        for _ in range(20):
            x = tuple(before)
            modes = [rng.randrange(2) for _ in inputs]
            for i, c in zip(bases, modes):
                x = array.cell(x, i+14, c)
            first = passes(x, 1)
            second = passes(first, 1)
            sixth = passes(second, 4)
            for i, c, s in zip(bases, modes, inputs):
                v = array.decide(s, c)
                self.assertEqual(dual.ports(x, i), s)
                self.assertEqual(first[i+14], v)
                self.assertEqual(second[i+32], v)
                self.assertEqual(dual.ports(sixth, i+70), dual.pair(v, v ^ (s >> 1)))

    def test_against_direct_forward(self):
        for s, c in product(range(4), range(2)):
            x = array.gate_seed(s, [c], 35)
            k = direct(pack(x), 35, (1 << 18)-2)
            self.assertEqual(bits(k, 35), passes(x, 2))
            self.assertEqual(k >> 32 & 1, array.decide(s, c))
            self.assertEqual(direct(k, 35, 2), pack(x))

    def test_command_patch(self):
        for s in range(4):
            x, y = (array.gate_seed(s, [b], 4100) for b in (0, 1))
            self.assertEqual(pack(x) ^ pack(y), 1 << 14)
            self.assertEqual(array.gate_seed(s, [1]*20, 4100), y)
            self.assertEqual(y[40:], array.origin(0, 4100)[40:])
            for n in (0, 11, 14, 15, 32, 110, 2800):
                self.assertEqual(array.gate_seed(s, [0, 1], n), x[:n])

    def test_same_command_future(self):
        for s in range(4):
            for seq in ([0, 1, 0, 1], [1]*8, [], [0]*3):
                r0, r1 = (list(array.gates(s, seq+[c], extra=8)) for c in (0, 1))
                n = len(seq)
                self.assertEqual(r0[:n], r1[:n])
                self.assertEqual(r0[n].pair, r1[n].pair)
                self.assertEqual(r0[n].high ^ r1[n].high, 1)
                for x, y in zip(r0[n:], r1[n:]):
                    self.assertNotEqual(x.output, y.output)

    def test_arbitrary_writes(self):
        rng = random.Random(28747)
        for s in range(4):
            for n in (0, 1, 2, 5, 16, 39):
                target = [rng.randrange(2) for _ in range(n)]
                script = array.compile_bits(s, target)
                z = list(array.gates(s, script, 2))
                self.assertEqual([r.high for r in z[:n]], target)
                self.assertEqual([r.pair & 1 for r in z[1:n+1]], target)

    def test_all_tables_in_one_bank(self):
        panels = [(s, f) for f in range(256) for s in range(4)]
        records = list(array.bank(panels, extra=0))
        self.assertEqual(len(records), 1024)
        for (s, f), r in zip(panels, records):
            self.assertEqual(r.pair, s)
            self.assertEqual(r.output, (f >> (2*s)) & 3)
            self.assertEqual(r.high, (s & 1) ^ (s >> 1))

    def test_fresh_pairs(self):
        panels = [(0, 0x7A), (3, 0xB5), (1, 0x9C)]
        records = list(array.bank(panels, extra=18))
        self.assertEqual([r.pair for r in records[3:]], [3, 2, 1]*6)
        for r, t in zip(records[2:], records[3:]):
            self.assertEqual(r.output, t.pair)
            self.assertEqual(r.high, t.pair & 1)

    def test_patch_bound(self):
        expected = array.origin(0, 1500)
        rng = random.Random(105)
        for n in (1, 2, 5, 20):
            panels = [(rng.randrange(4), rng.randrange(256)) for _ in range(n)]
            cut = (n-1)*110
            x = array.bank_seed(panels, cut+1500)
            self.assertEqual(x[cut+122:], expected[122:])
            for k in (0, 40, cut, cut+110, cut+122):
                self.assertEqual(x[:k], array.bank_seed(panels, k))

    def test_simultaneous_high_writes(self):
        panels = [(s, 237-32*s) for s in range(4)]
        before = passes(array.bank_seed(panels, 440), 2)
        for target in product(range(2), repeat=4):
            y, z, w = array.targets(panels, target)
            for j in range(len(before)):
                if j % 110 != 32:
                    self.assertEqual(y[j], before[j])
            for k, v in enumerate(target):
                i = k*110
                a = panels[k][0] & 1
                self.assertEqual(y[i+32], v)
                self.assertEqual(z[i+32], v ^ (1-a))
                self.assertEqual(dual.ports(w, i), dual.pair(a, v ^ a))

    def test_clear_preserves_unused_stock(self):
        x, y = array.clear_probe(1600)
        self.assertEqual(x[110:], y[110:])
        for k in range(15):
            i = 70*(k+1)
            self.assertNotEqual(dual.ports(x, i), 0)
            self.assertEqual(dual.ports(y, i), 0)
            x = passes(x, 6)
            y = passes(y, 6)

    def test_two_ordinary_inputs(self):
        x = array.origin(1, 600)
        y = array.cell(passes(x, 2), 32, 0)
        altered = bits(direct(pack(y), 600, 2), 600)
        self.assertEqual(x[:32], altered[:32])
        self.assertEqual(x[37:], altered[37:])
        self.assertEqual(dual.ports(altered, 0), 3)
        self.assertEqual(passes(altered, 2), y)
        self.assertEqual(passes(altered, 6), array.clear_probe(600)[1])

    def test_invalid_inputs(self):
        with self.assertRaises(ValueError):
            array.compile_bits(0, [2])
        with self.assertRaises(ValueError):
            list(array.gates(4))
        with self.assertRaises(ValueError):
            list(array.gates(1, [2]))
        with self.assertRaises(ValueError):
            list(array.bank([]))
        with self.assertRaises(ValueError):
            array.targets([(3, 0x9C)], [])
        with self.assertRaises(ValueError):
            array.clear_probe(109)


if __name__ == "__main__":
    unittest.main()
