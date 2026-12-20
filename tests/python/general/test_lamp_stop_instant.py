"""Same-row state of the fixed four-bit board, including the writer diagnostic."""
from itertools import product
import unittest

from research.general.lamp_stop import instant


class InstantReadout(unittest.TestCase):
    def test_same_row(self):
        self.assertEqual(len(set(instant.SITES)), 11)
        self.assertNotIn(3, instant.SITES)
        for w in map("".join, product("01", repeat=4)):
            with self.subTest(word=w):
                ordinary, changed = instant.compare(w)
                stored = "01"*w[1::2].count("1")
                self.assertEqual(ordinary.contacts[4][1].tape, stored)
                self.assertEqual(ordinary.report, None if stored else 120)
                self.assertEqual(changed is None, bool(stored))

    def test_closure(self):
        self.assertEqual(instant.closure(), 28*16*2*16)

    def test_write(self):
        normal, changed = instant.compare("1010", backend="python")
        self.assertEqual([q.tape for _, q in normal.contacts],
                         ["1010", "010", "10", "0", ""])
        self.assertEqual([q.tape for _, q in changed.contacts[:8]],
                         ["1010", "110", "1001", "001", "01", "1", "01", "1"])
        self.assertIsNone(changed.report)

    def test_rejections(self):
        with self.assertRaises(ValueError):
            instant.decode("1"*12)
        with self.assertRaises(ValueError):
            instant.replay("0111", edit=True)
