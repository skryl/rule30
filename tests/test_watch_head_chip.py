import unittest
from itertools import product

from research.general.orbits.orbits import EXE, sample
from research.watch_head.chip import watch_head_chip as chip


class Chip(unittest.TestCase):
    def test_phase_letters(self):
        self.assertEqual(len(chip.LEFT), 3495)
        self.assertEqual(chip.field(chip.PACE*15)[1], 8)
        for d, m in product(range(2), range(4)):
            low, p = chip.field(chip.DATA[d]+chip.OP[m])
            self.assertEqual((len(low), p, int(low[161])), (243, 3, d))
            self.assertEqual([i for i, s in enumerate(chip.SITES) if low[s] == "1"], [m])
            for k in range(15):
                word, out = chip.field(chip.DATA[d]+chip.OP[m], k)
                other_data = chip.field(chip.DATA[1-d]+chip.OP[m], k)[0]
                other_op = chip.field(chip.DATA[d]+chip.OP[(m+1) % 4], k)[0]
                self.assertEqual(out, (k+10) % 15)
                self.assertEqual(word[:157], other_data[:157])
                self.assertNotEqual(word[157:], other_data[157:])
                self.assertEqual(word[157:], other_op[157:])
                self.assertNotEqual(word[:157], other_op[:157])

    def test_fixed_exteriors(self):
        for n in range(17):
            x = chip.install([(6, 1)]*n)
            self.assertEqual((x.left, x.right), (chip.LEFT, "0"))
            self.assertEqual((x.start, len(x.data)), (-962*n-233*(-n % 15), 5-x.start))
            self.assertEqual(x.data[-5:], "01001")
            expected = chip.field(chip.PACE*16, (8+7*n) % 15)[0]
            actual = "".join(str(x[i]) for i in range(-962*n-233*16, -962*n))
            self.assertEqual(actual, expected)

    def test_all_tables(self):
        self.assertEqual(set(chip.TABLES), set(range(16)))
        for f, q, d in product(range(16), range(2), range(2)):
            _, log = chip.replay([(f, d)], q)
            value = (f >> (q+2*d)) & 1
            self.assertEqual(log[0].result, value)
            self.assertEqual(log[0].tick, 683-15*value)
            self.assertEqual(log[0].site, log[0].tick-959)

    def test_raw_light_cone(self):
        x = chip.install([(8, 1)], 1)
        for k, row in enumerate(x.cone(-73, -69, 170)):
            if k == 170:
                self.assertEqual(row, (0, 1, 0, 1, 1))
        bits = chip.field(chip.DATA[1]+chip.OP[3])[0]
        for q in (0, 1):
            y = chip.install([(8, 1)], q)
            self.assertEqual(y.data[-248:-5], bits)
            for tail in ("0", "1", "010001", "1001101011011"):
                z = type(y)(y.data, y.start, y.left, tail)
                self.assertEqual(sample(z, [(170, -73, 5)], "python")[1], [f"010{q}1"])

    def test_branch(self):
        jobs = [(6, 1), (8, 1)]
        _, log = chip.replay(jobs, backend="python")
        _, other = chip.replay(jobs, toggle=1)
        self.assertEqual(log[0], other[0])
        self.assertEqual((log[0].result, log[0].tick, log[0].site), (1, 668, -291))
        self.assertEqual(log[1], chip.Output(1, 8, 1, 1, 1, 1336, -585))
        self.assertEqual(other[1], chip.Output(1, 8, 1, 0, 0, 1351, -570))
        _, masked = chip.replay([(6, 1), (8, 0)], toggle=1)
        self.assertEqual((masked[1].result, masked[1].tick), (0, 1351))

    def test_parity(self):
        jobs = [(6, int(d)) for d in "10110"]
        _, log = chip.replay(jobs)
        self.assertEqual([r.result for r in log], [1, 1, 0, 1, 1])
        for i in range(5):
            _, alt = chip.replay(jobs, backend="python", toggle=i)
            self.assertEqual(alt[:i], log[:i])
            self.assertEqual([v.result for v in alt[i:]], [1-r.result for r in log[i:]])
            self.assertEqual(alt[-1].tick, 683*5-15*sum(r.result for r in alt))

    def test_limits(self):
        self.assertEqual(chip.replay([], initial=1)[1], [])
        self.assertIsNone(chip.first_alarm([], initial=0, limit=500)[1])
        with self.assertRaises(ValueError):
            chip.install([(16, 0)])
        with self.assertRaises(ValueError):
            chip.install([(8, 2)])
        with self.assertRaises(ValueError):
            chip.install([], 2)
        with self.assertRaises(ValueError):
            chip.replay([], toggle=0)

    @unittest.skipUnless(EXE.is_file(), "long native replay")
    def test_native_detector(self):
        self.assertEqual(chip.first_alarm([], 1)[1], 40318)
        self.assertEqual(chip.first_alarm([(6, 1), (8, 1)])[1], 47500)
        self.assertIsNone(chip.first_alarm([(6, 1), (8, 0)])[1])
        odd = [(6, int(d)) for d in "10110"]
        even = [(6, int(d)) for d in "10111"]
        self.assertEqual(chip.first_alarm(odd)[1], 62001)
        self.assertIsNone(chip.first_alarm(even)[1])

    @unittest.skipUnless(EXE.is_file(), "long native replay")
    def test_long_program(self):
        jobs = [(k % 16, k//16 % 2) for k in range(64)]
        _, log = chip.replay(jobs)
        self.assertEqual(log[-1], chip.Output(63, 15, 1, 1, 1, 43172, -18393))


if __name__ == "__main__":
    unittest.main()
