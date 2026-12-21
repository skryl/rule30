from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_scan as scan


class ScanTest(TestCase):
    def test_bitplanes(self):
        # Check every crossing against the scalar five-trit checker.
        for raw in (0, 1, 0x2F3A1819, 0x4721B78F, (1 << 44)-1):
            for marker in scan.prime.PATTERNS:
                trace = scan.Q*3+marker
                widths = (14, 10, 10, 10)
                rest = tuple(map(int, trace))
                bits = raw
                for w in widths:
                    rest = scan.prime._piece(w, bits % (1 << w), rest)
                    bits >>= w
                self.assertEqual(scan._image(raw, widths, trace), "".join(map(str, rest)))

    def test_structural(self):
        for s, n in ((scan.SHORT, 29), (scan.MEDIUM, 30), (scan.LONG, 37)):
            self.assertEqual(len(set(s.positions)), len(s.positions))
            self.assertEqual((len(s.positions)+1)//2, n)
            self.assertEqual(s.positions[0], 0)
            self.assertLessEqual(s.first, s.shift)
            self.assertLessEqual(max(s.positions), s.pivot)
            self.assertNotEqual(tuple(sorted(s.positions)), s.positions)
            self.assertEqual([scan._correct(s, j) for j in (1, 2, 3, 4)],
                             [(0, 0), (0, 1), (s.u+s.v+2, 0), (s.u+1, 0)])
            with self.assertRaises(ValueError):
                s.expected(-1)
            with self.assertRaises(ValueError):
                s.expected(len(s.positions))

    def test_fused_field(self):
        s = scan.MEDIUM
        value, width, prelude = scan.combined(s)
        self.assertEqual((width, len(prelude)), (13046, 10116))
        self.assertEqual((s.width, s.ticks), (45384, 30252))
        self.assertEqual(len(scan._input(s)), 2100)
        drive = scan.Q*s.pivot+scan.Q[:8]
        out, _ = scan.prime._feed(width, value, tuple(map(int, drive)))
        self.assertTrue("".join(map(str, out)).startswith(prelude))

    def test_open_and_forward(self):
        # The command-line --all flag checks all positions of a selected device.
        for s, j in ((scan.SHORT, 0), (scan.SHORT, 2), (scan.MEDIUM, 58), (scan.LONG, 73)):
            with self.subTest(length=len(s.positions), slot=j):
                _, _, count, bit = scan.local(s, j)
                self.assertEqual((count, bit), s.expected(j))
                suffix = "11000101110"
                _, actual, carry, tail = scan.replay(s, j, suffix)
                self.assertEqual((actual, carry, tail), (count, bit, suffix))
