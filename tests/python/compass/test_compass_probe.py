from itertools import product
from unittest import TestCase

from research.compass.probe import compass_probe as p
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


class TestCompassProbe(TestCase):
    def test_seed(self):
        self.assertEqual(cone(p.encode(), -25, 5), "11100"*5+"00000")
        self.assertIsNone(p.predict("", 0))
        for bits in ("1", "11100", "0000101"):
            row = p.encode(bits)
            for j in range(row.start-25, 5):
                i = p.loc(0)-j
                diff = 0 <= i < len(bits) and bits[i] == "1"
                self.assertEqual(row[j], int(j < 0 and j % 5 < 3) ^ diff)

    def test_all_gates(self):
        # Disjoint cones. Both ideal neighbors and arbitrary right inputs
        # are in increasing site order. The five data bits are E,D,C,B,A.
        blocks, writes, restores, expected = [], [], [], []
        for phase, data, extra in product(range(5), range(16), range(32)):
            a = int(phase >= 3)
            e, d, c, b = map(int, f"{data:04b}")
            m = int(phase in (1, 4))
            start = len(blocks)*23
            guard = "".join(str(int((phase+i) % 5 < 3)) for i in range(1, 14))
            blocks.append(f"{data:04b}{a}{guard}{extra:05b}")
            delta = 2 if a != b else 3 if c == m else 4
            writes.append((5, start+5, 5))
            restores.append((10, start+10+4-delta, 1))
            expected.append(((a, b, c, d, e), m, delta))
        _, observed = sample(Row("".join(blocks), 0), writes+restores)
        n = len(blocks)
        self.assertEqual(n, 2560)
        for (old, m, delta), block, value in zip(expected, observed[:n], observed[n:]):
            a, b, c, d, e = old
            new = tuple(map(int, block[::-1]))
            self.assertEqual(new[:delta], old[:delta])
            self.assertEqual(new[delta], 1-old[delta])
            self.assertEqual(new[2], c ^ (a != b))
            self.assertEqual(new[3], d ^ (1-m) ^ ((a == b) & c))
            self.assertEqual(int(value), old[delta])

    def test_orbit(self):
        scans = p.replay("", range(1, 257))
        taps = (0, 1, 3, 5, 7, 9, 12, 16, 22)
        for n, scan in enumerate(scans, 1):
            self.assertEqual(scan.depth, taps[(n & -n).bit_length()-1])
            self.assertLessEqual(scan.depth+2, scan.target)
            self.assertLessEqual(scan.target, scan.depth+4)
        self.assertEqual(scans[-1].tick, 8202)

    def test_loader(self):
        suffix = "1100101"
        for n, d, delta, old in product((0, 1, 14), (0, 3, 19, 20, 88),
                                         (2, 3, 4), range(2)):
            bits = p.load(n, d, delta, old, suffix)
            scan, = p.replay(bits, [n])
            self.assertEqual((scan.depth, scan.target), (d, d+delta))
            self.assertEqual(scan.written, 1-old)
            _, (word,) = sample(p.encode(bits), [(32*n, 32*n+p.loc(scan.target)-7, 8)])
            self.assertEqual(word[::-1], str(old)+suffix)
        self.assertEqual(p.load(1, 3, 2, 1, suffix, "python"),
                         p.load(1, 3, 2, 1, suffix))

    def test_delayed_xor(self):
        case = p.transfer(repeats=2)
        self.assertEqual((case.early.target, case.receiver, case.diagnostic), (4, 6, 6))
        self.assertEqual(case.table, ((0, 0, 0, 6, 9), (0, 1, 1, 9, 11),
                                      (1, 0, 1, 4, 6), (1, 1, 0, 4, 6)))
        self.assertEqual(p.transfer(14, 32, 1, "python"), case)
        for n, m, u, v in ((1, 32, 6, 6), (8, 128, 12, 11), (32, 256, 14, 13)):
            case = p.transfer(n, m)
            self.assertEqual((case.receiver, case.diagnostic), (u, v))

    def test_literal(self):
        positions = [(448, 430), (453, 435), (458, 440), (1024, 1004),
                     (1026, 1008), (1029, 1009)]
        windows = [(t, j, 1) for t, j in positions]
        for b, c in product(range(2), repeat=2):
            row = p.encode(p.program(4, 6, b, c))
            _, normal = sample(row, windows)
            self.assertEqual(list(map(int, normal)), [1-b, b, 1-b, 1-c, b, (1-c) ^ b])
            # Separate run intervening only after the earlier write.
            _, changed = sample(row, windows, flip=(453, 435))
            self.assertEqual(list(map(int, changed[3:])), [1-c, 1-b, c ^ b])

    def test_nand(self):
        for d, a, b, f in product((0, 1, 4, 19, 20, 51, 200), *[range(2)]*3):
            w = 1-(a & b)
            self.assertEqual(p.nand(d, a, b, f, 2 if d == 0 else 1), (w, f ^ w))
        self.assertEqual(p.nand(4096, 1, 1, 0), (0, 0))

    def test_errors(self):
        for call, args in ((p.load, (0, 0, 5, 0)), (p.transfer, (1, 2)),
                           (p.transfer, (0, 10)), (p.program, (2, 2, 0, 0)),
                           (p.nand_input, (1, 0, 2, 0)), (p.nand, (1, 0, 0, 0, 0)),
                           (p.predict, ("", -1)), (p.replay, ("", [0]))):
            with self.assertRaises(ValueError):
                call(*args)
