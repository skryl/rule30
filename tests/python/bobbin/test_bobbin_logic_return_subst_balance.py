"""Literal and marked encodings of a balanced register."""
from functools import cache
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_subst_balance as balance
from research.bobbin.logic_return.bobbin_logic_return_fold import drive


def expanded(word, bit):
    raw, root, index = balance.install(word, bit)

    @cache
    def text(node):
        if node < 3:
            return ("", "0", "1")[node]
        a, b = raw.nodes[node]
        return text(a)+text(b)

    return text(root), index


class TestBalance(TestCase):
    def test_histories(self):
        self.assertEqual(len(balance.WRITE), 22)
        self.assertEqual(len(balance.TERMINAL), 357)
        for i, d in enumerate("02"):
            t = ("022", "220")[i]
            self.assertEqual(drive(balance.WRITE, d), (balance.LEAVE, t))
            for b, lane in enumerate(balance.LANE):
                self.assertEqual(len(lane), 16)
                self.assertEqual(drive(lane, t), (lane, "02"[i ^ b]))
                self.assertEqual(len(balance.terminal(b)), (202, 371)[b])

    def test_bit_positions(self):
        off, i = expanded("01", 0)
        on, j = expanded("01", 1)
        edit, _ = expanded("11", 0)
        self.assertEqual(i, j)
        self.assertEqual(off[:i]+"1"+off[i+1:], on)
        self.assertEqual(off[i], "0")
        self.assertEqual(off[:5], "10000")
        self.assertEqual(edit, "00100"+off[5:])

    def test_controlled(self):
        for w in ("", "100", "0110100"):
            for b in range(2):
                a, z = balance.replay(w, b)
                self.assertEqual((a.sweeps, z.sweeps), (22, 38))
                self.assertEqual(z.bits, 56_386+28_775*len(w))
                if w == "0110100":
                    self.assertEqual(a.commands, (3_328_960, 3_329_065)[b])
                    self.assertEqual(z.commands, (3_356_715, 3_361_895)[b])
                    self.assertEqual(z.state.ones[:7], tuple(map(int, ("0220200", "2002022")[b])))

    def test_script(self):
        for w, modes in (("", "01"), ("001", ""), ("0110100", "1101"), ("011", "110")):
            end = balance.scripted(w, modes)
            expected = tuple(2*(int(x) ^ (modes.count("1") % 2)) for x in w)
            self.assertEqual(end.sweeps, 38*len(modes))
            self.assertEqual(end.state, (0, expected))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            balance.install("012", 1)
        with self.assertRaises(ValueError):
            balance.install("01", 2)
        with self.assertRaises(ValueError):
            balance.scripted("01", "12")
