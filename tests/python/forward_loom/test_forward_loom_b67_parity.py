import unittest

from research.forward_loom.b67_parity.forward_loom_b67_parity import SEED, board, replay, source, table, word
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class Fork(unittest.TestCase):
    def test_long_header(self):
        self.assertEqual(list(map(len, table("1011"))), [12, 12, 8, 8, 12, 36, 0, 0])
        a, b = board("010"), board("000", "1111111")
        self.assertEqual((a.left, a.right), (b.left, b.right))
        self.assertEqual(a.data[-88:], "".join(table("1011")))

    def test_literal_tape(self):
        for bits in words(3):
            t = source(bits)
            odd = bits.count("1") % 2
            self.assertEqual(t.flags, "".join(str(bits[:k].count("1") % 2)
                                             for k in range(len(bits)+1)))
            self.assertEqual(t.selected, "0"*len(SEED) if odd else SEED)
            self.assertEqual(t.empty is not None, bool(odd))
            self.assertEqual(t.cycle, None if odd else 1872)

    def test_variable(self):
        for p in ("01", "1111", "101100", "10100001"):
            for w in ("01", "11"):
                a, b = (source(w, "101", p, h) for h in (5, 6))
                self.assertGreater(b.commands, a.commands)
                self.assertEqual(a.continuation, b.continuation)
                self.assertEqual(a.selected, "101" if w == "11" else "000")
        with self.assertRaises(ValueError):
            word("1", h=1)
        with self.assertRaises(ValueError):
            word("1", payload="1100")


@unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
class Physical(unittest.TestCase):
    def test_tape_and_detector(self):
        for bits in ("", "1101", "1100"):
            a, b = replay(bits), source(bits)
            self.assertEqual((a.flags, a.printed), (b.flags, b.selected))
            self.assertEqual(a.alarm is None, b.empty is None)
            if bits == "1101":
                self.assertEqual((a.loss, a.alarm, b.empty), (83496, 83497, 146048))

    def test_all_writes(self):
        for i in range(4):
            r = replay("1101", flip=i)
            self.assertEqual(r.printed, SEED)
            self.assertIsNone(r.alarm)

    def test_print_any(self):
        for bits in ("1", "11"):
            data = bits, "1101001", "11111011"
            r, t = replay(*data), source(*data)
            self.assertEqual(r.printed, t.selected)


if __name__ == "__main__":
    unittest.main()
