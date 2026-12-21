import itertools
import unittest

from research.bobbin.logic_dial.bobbin_logic_dial import Binary
from research.bobbin.logic_return.bobbin_logic_return_cycler_head import (
    Summary, Watch, bank, head, report, router, suffix, threshold,
)


class TestCyclerHead(unittest.TestCase):
    def test_high_label_summary(self):
        raw = Binary()
        for seq in itertools.product('01', repeat=7):
            bits = ''.join(seq)
            node = raw.literal(bits)
            for k in range(9):
                self.assertEqual(suffix(raw, node, k), bits[max(0, len(bits)-k):])
            for q in range(5):
                highs = ''.join('1' if (q+i) % 5 == 1 else '0'
                                for i, b in enumerate(bits) if b == '1')
                runs = highs.split('0')
                expected = Summary(highs.count('1'), max(map(len, runs)), len(runs[0]),
                                   len(runs[-1]), '0' not in highs)
                self.assertEqual(report(raw, node, q), expected)

    def test_motif_on_every_split(self):
        bits = '0'*4+'00100'*14+'1'+'00100'*14+'1'
        for k in range(len(bits)+1):
            watch = Watch(14)
            watch.feed(0, bits[:k])
            watch.feed(k, bits[k:])
            self.assertEqual(watch.ends, [74])

    def test_threshold(self):
        self.assertEqual(threshold(2), 14)

    def test_growing(self):
        watch = Watch(14)
        a = head(2, 5, 3, 15, watch)
        self.assertEqual(a, (19132845, 732275001, Summary(107853163, 13, 0, 0, False)))
        self.assertEqual(watch.ends, [732276659, 732276894, 732277144, 732277409])

    def test_holding(self):
        watch = Watch(14)
        a = head(2, 3, 3, 15, watch)
        self.assertEqual(a, (19132835, 732402211, Summary(108488321, 13, 0, 0, False)))
        self.assertFalse(watch.ends)

    def test_rates(self):
        regs = ((3, 0, 3), (7, 2, 1), (4, 1, 0))
        self.assertEqual(bank(2, 3, regs, 3), (
            39438360, 1509440121, ((3, 7, 4), (3, 9, 5), (3, 11, 6), (3, 13, 7))))
        self.assertEqual(bank(2, 5, regs, 3), (
            39438370, 1509173661, ((3, 7, 4), (6, 8, 4), (9, 9, 4), (12, 10, 4))))

    def test_addend(self):
        regs = ((7, 4, 1, (0, 1)),)
        self.assertEqual(router(2, 3, regs, 3), (
            38913995, 1489268931, (((7, 0), (1, 4)), ((7, 0), (5, 4)),
                                   ((7, 0), (9, 4)), ((7, 0), (13, 4)))))
        self.assertEqual(router(2, 5, regs, 3), (
            38914005, 1488992656, (((7, 4), (1, 0)), ((11, 4), (1, 0)),
                                   ((15, 4), (1, 0)), ((19, 4), (1, 0)))))

    def test_two_addends(self):
        regs = ((2, 13, 0, (0, 1)), (0, 42, 1, (1, 0)))
        self.assertEqual(router(2, 5, regs, 3)[-1][-1],
                         ((41, 13), (0, 0), (0, 0), (127, 42)))

    def test_unsupported(self):
        with self.assertRaises(ValueError):
            head(2, 2, 3, 2)
        with self.assertRaises(ValueError):
            bank(2, 3, ((2, 0, -1),), 2)
        with self.assertRaises(ValueError):
            Watch(0)
