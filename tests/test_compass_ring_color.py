from itertools import islice, product
from unittest import TestCase

from research.compass.ring_color.compass_ring_color import Scan, block, tail
from research.compass.ring_peak.compass_ring_peak import arithmetic
from research.general.rule30.rule30 import words


def direct(table, word):
    # From two records after end onward the colour period is 12. Detect
    # a repeated receiver state at the same phase, rather than using
    # the compiler's size bound.
    rows = list(arithmetic(word, extra=12))
    state = 0
    for _, c in rows[:-12]:
        state = table[state][c]
        if state is None:
            return True
    seen = set()
    while state not in seen:
        seen.add(state)
        for _, c in rows[-12:]:
            state = table[state][c]
            if state is None:
                return True
    return False


class TestCompassRingColor(TestCase):
    def test_all_blocks(self):
        for w in words(9):
            seq = [c for _, c in arithmetic(w, extra=26)]
            expected = []
            for j, bit in enumerate(w):
                expected.extend(block(j % 3, bit, w[j+1:j+2] or None))
            expected.extend(islice(tail(len(w) % 3), 28))
            self.assertEqual(seq, expected)

    def test_binary_filters(self):
        samples = list(words(4))
        for k in (0, 1, 4, 7, 12):
            for switches in product((None, 0, 1), repeat=4):
                table = tuple(tuple(switches[2*q+(c == k)] for c in range(13))
                              for q in range(2))
                dfa = Scan(table)
                for word in samples:
                    self.assertEqual(dfa.check(word), direct(table, word))

    def test_late(self):
        # This signal occurs after all data and the terminal, even on empty.
        table = tuple((q+1 if q < 33 else None,)*13 for q in range(34))
        self.assertTrue(Scan(table).check(""))
        self.assertTrue(direct(table, ""))

    def test_malformed(self):
        for t in ((), ((0,),), ((2,)*13,)):
            with self.assertRaises(ValueError):
                Scan(t)
