from itertools import product
import unittest

from research.quick_library.overview import quick_library as lib


class Library(unittest.TestCase):
    def test_certificates(self):
        lib.validate()

    def test_independent_cells(self):
        for wait, gate in [(0, 12), (7, 9)]:
            ref = lib.seed(wait, gate, 0, 0, "00100")
            self.assertEqual(ref.start, 1-lib.margin(wait, 1))
            self.assertEqual((len(ref.left), ref.right), (2145, "0"))
            for a, b in product(range(2), repeat=2):
                r = lib.seed(wait, gate, a, b, "00100")
                self.assertEqual((r.left, r.start), (ref.left, ref.start))
                self.assertEqual([i+r.start for i, (x, y) in enumerate(zip(r.data, ref.data)) if x != y],
                                 [k for k, v in [(21, a), (23, b)] if v])
                self.assertEqual([r[j] for j in range(69, 77)], [0, 0, 1, 0, 0, 1, 0, 0])

    def test_tables(self):
        for gate, a, b in product(range(16), range(2), range(2)):
            _, answer, _, reports = lib.replay(0, gate, a, b, "100010")
            self.assertEqual(answer, (gate >> (2*a+b)) & 1)
            self.assertEqual(reports, [] if answer else [161])

    def test_alarm(self):
        for wait, gate, a, b in [(6, 6, 1, 1), (3, 8, 1, 1), (12, 1, 1, 0)]:
            out = lib.replay(wait, gate, a, b, "01101001", lib.WATCH, cycles=11)
            alt = lib.replay(wait, gate, a, b, "01101001", lib.WATCH, cycles=11,
                             backend="python")
            self.assertEqual(out[1:], alt[1:])
            self.assertEqual(len(out[2]), 11)
            self.assertTrue(out[3])
            self.assertEqual(out[3][-1], 215+8*wait+108*10)

    def test_mixed(self):
        ops = ("sample", "sample", "emit", "clear", "emit")
        for gate in [0, 15]:
            _, _, _, reports = lib.replay(4, gate, 1, 0, ops=ops, extra=1024)
            self.assertEqual(reports[-1], 161+32+4*54)
        self.assertEqual(lib.replay(0, 0, 1, 1, ops=())[3], [])

    def test_codebook(self):
        for wait, gate in [(0, 0), (9, 11), (10, 6)]:
            for ops in [(), ("emit", "sample", "clear")]:
                bits = lib.packet(wait, gate, ops, 1, 0, "010")
                self.assertEqual(lib.compile_packet(bits), lib.seed(wait, gate, 1, 0, "010", ops))
        self.assertEqual(lib.packet(2, 6, ("sample", "emit", "clear"), 1, 0, "01"),
                         "110" "0110" "000110" "11" "10" "01")

    def test_invalid(self):
        self.assertRaises(ValueError, lib.packet, 0, 1, ("stop",), 1, 0)
        self.assertRaises(ValueError, lib.compile_packet, "111111")
        self.assertRaises(ValueError, lib.compile_packet, "000000000")
        self.assertRaises(ValueError, lib.program, -1, 8)
        self.assertRaises(ValueError, lib.program, 2, 17)
        self.assertRaises(ValueError, lib.data, 0, 2, "")
        self.assertRaises(ValueError, lib.data, 0, 1, "3")
        self.assertRaises(ValueError, lib.replay, 0, 1, 0, 0, cycles=0)
        self.assertRaises(ValueError, lib.replay, 0, 1, 0, 0, ops=(), cycles=5)
