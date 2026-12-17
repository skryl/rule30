"""All five states, all physical steps and a late independent one-cell intervention."""
from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.double_relay.badge.double_relay_badge import (Book, CYCLE, ROWS, install, instructions,
                                label, observe, read)
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program


class Tables(unittest.TestCase):
    def test_all_rows(self):
        for mask, row in enumerate(ROWS):
            self.assertEqual(sorted(row), list(range(5)))
            for q in range(5):
                x = label(mask, q)
                self.assertNotEqual(x, row[x])
                expected = None if q == 0 else (mask >> (4-q)) & 1
                self.assertEqual(read(x, row[x]), expected)
                self.assertEqual(label(mask, x), q)

    def test_every_pair_of_masks(self):
        for mask, other, offset in product(range(16), range(16), range(5)):
            for move in ((offset,)*5, tuple((i+offset) % 5 for i in range(5))):
                c, d, e = instructions(mask, move, other)
                for q in range(5):
                    x = label(mask, q)
                    self.assertEqual(c[x], x)
                    self.assertEqual(e[d[x]], label(other, move[q]))

    def test_local_validation(self):
        rules = Program(("1",))
        words = (("1", "11", "111", "1111"),)
        stay = ((1, 2, 3, 4),)
        self.assertEqual(Book(rules, words, stay).mask(0), 15)
        for invalid in ((), ((0, 0, 0, 0),), ((1, 2, 3),), ((1, 2, 3, 5),)):
            with self.assertRaises(ValueError):
                Book(rules, words, invalid)
        with self.assertRaises(ValueError):
            Book(rules, (("", "1", "1", "1"),), stay)
        with self.assertRaises(ValueError):
            Book(Program(("1", "0")), words, stay)
        for q, steps in ((5, 2), (1, 0), (-1, 1)):
            with self.assertRaises(ValueError):
                install(CYCLE, q, steps)


def expected(q, count):
    word = ("",)+CYCLE.words[0]
    hits = [int(w[0]) if w else None for _, w in CYCLE.tag.states(word[q], count-1)]
    return hits+[None]*(count-len(hits))


@unittest.skipUnless(INVERSE_EXE.is_file() and EXE.is_file(), "build orbit_fast and preload_fast")
class Physical(unittest.TestCase):
    def test_all_inputs(self):
        for q, date in enumerate((19201, None, 137389, 78295, 58597)):
            hits = observe(install(CYCLE, q, 8))
            self.assertEqual(hits, [(19201+19698*i, b) for i, b in enumerate(expected(q, 8))])
            self.assertEqual(next((t for t, b in hits if b is None), None), date)

    def test_changed_packet(self):
        start = 3
        hits = observe(install(CYCLE, 1, 11), edit=start)
        want = expected(1, start)+expected(2, 11-start)
        self.assertEqual(hits, [(19201+19698*i, b) for i, b in enumerate(want)])
        self.assertEqual(next(t for t, b in hits if b is None), 196483)


if __name__ == "__main__":
    unittest.main()
