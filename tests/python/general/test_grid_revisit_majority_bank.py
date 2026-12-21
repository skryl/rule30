import unittest

from research.general.grid_revisit import grid_revisit_majority_bank as bank
from research.general.grid_revisit.grid_revisit_visit import feed


class BankTests(unittest.TestCase):
    def test_pins(self):
        for mode in (0, 1):
            for p in ("AWVEOS", "AAA"):
                for stock in ("0", "1", "10010101"):
                    x = bank.board(p, "0"*len(p), mode, stock)
                    self.assertEqual(x.start, -bank.zero.signed.date(len(p))-2-len(stock))
                    for j in range(len(p)):
                        bits = "0"*j+"1"+"0"*(len(p)-j-1)
                        y = bank.board(p, bits, mode, stock)
                        self.assertEqual([x.start+k for k, (a, b) in enumerate(zip(x.data, y.data))
                                          if a != b], [bank.zero.signed.pin(p, j)])

    def test_generated_select(self):
        for p, bits in (("A"*16, "1"*16), ("A"+"O"*16, "1"+"0"*16),
                        ("AAEOAOESSS", "1100100111"), ("AS", "11"),
                        ("AAWVE", "11110")):
            count = list(bank.zero.signed.expected(p, bits))[-1]
            for mode in (0, 1):
                for stock in ("011110010000101", "1"+"01"*63):
                    y = bank.replay(p, bits, mode, stock)
                    self.assertEqual(y.count, count)
                    self.assertEqual(y.control, mode ^ int(count > 0))
                    self.assertEqual(len(y.changed), count//4+1)
                    for a, samples in ((mode, y.issued), (1-mode, y.changed)):
                        x = int(stock[::-1], 2)
                        for s in samples:
                            self.assertEqual(s, f"{x:0{len(stock)}b}"[::-1])
                            x = feed(x, bank.WAVE[a]) & ((1 << len(stock))-1)

    def test_invalid(self):
        for x in ("", "013"):
            with self.assertRaises(ValueError):
                bank.board("A", "1", 1, x)
        with self.assertRaises(ValueError):
            bank.path(-1, 0, 1)
