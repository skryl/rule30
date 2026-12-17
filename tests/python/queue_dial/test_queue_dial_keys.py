from unittest import TestCase

from research.queue_dial.fold.queue_dial_fold import layout
from research.queue_dial.keys.queue_dial_keys import CUT, replay, row, wires
from research.queue_veto.front.queue_veto_front import train
from research.queue_veto.parity.queue_veto_parity import walk
from research.general.rule30.rule30 import words


class DialKeysTest(TestCase):
    def test_column_installation(self):
        for label in words(4):
            current = int(row(label).data[::-1], 2)
            ready = 9*len(label or "0")+1
            self.assertEqual(walk(current, ready), train(label) << CUT)
            checks = list(wires(label))
            self.assertEqual(len(checks), 3*len(label or "0")-2)
            for t, i, v in checks:
                self.assertEqual(walk(current, t) >> (CUT+i-t) & 1, v)

    def test_reversal(self):
        for d, word in ((0, "0"), (0, "1"), (0, "010"), (0, "110"), (1, "0"), (1, "1")):
            m = len(layout(d, word)[1])-1
            _, count, distinct = replay(d, word, full=False)
            self.assertEqual(count, 7)
            self.assertEqual(distinct, 5)
            self.assertGreater(m, 2)

    def test_all_single_wires(self):
        for word in ("0", "1"):
            self.assertEqual(replay(0, word)[1:], (43, 29))

    def test_bad_bit(self):
        with self.assertRaises(ValueError):
            row("0102")
