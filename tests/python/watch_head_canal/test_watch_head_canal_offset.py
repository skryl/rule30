import unittest
from itertools import product

from research.watch_head_canal.offset.watch_head_canal_offset import (
    PERIOD, advance, check, controls, decode, entry, plan, put, raw, reduced,
)
from research.watch_head_canal.square.watch_head_canal_square import source


def fold(word, table, state):
    for b in word:
        state = table[2*state+b]
    return state


class OffsetTest(unittest.TestCase):
    def test_first_dates(self):
        contacts, stamps = set(), set()
        for xs in product((0, 1), repeat=2):
            contact, stamp = check(0, xs)
            contacts.add(contact)
            stamps.add(stamp)
            self.assertEqual(decode(0, stamp), xs)
        self.assertEqual((len(contacts), len(stamps)), (4, 4))
        self.assertEqual(plan(0).stamp.bit_length(), 597561)

    def test_packed_dates(self):
        for n, i, bits in ((1, 3559, 5757555), (2, 11399, 22215045)):
            xs = tuple(int(j % 3 != 1) for j in range(2*(n+1)**3))
            _, stamp = check(n, xs)
            self.assertEqual(plan(n).command, i)
            self.assertEqual(stamp.bit_length(), bits)

    def test_raw_changes_only(self):
        n = 2
        xs = tuple(j % 2 for j in range(54))
        for i, z, opened in (
            (None, 0, False), (0, 1, False), (1, 0, False), (None, 0, True), (1, 0, True)
        ):
            w = raw(n, i, z, opened)
            y = put(n, xs, w)
            self.assertEqual(PERIOD*(entry(y)-entry(w)), advance(n, xs))
            self.assertEqual(source(w), source(y))
            for p in range(n+1):
                self.assertEqual(controls(n, w, p), controls(n, y, p))

    def test_scanners_with_shared_flags(self):
        n = 3
        xs = tuple(int(j % 5 < 2) for j in range(128))
        v = put(n, xs, raw(n))
        faults = tuple(put(n, xs, raw(n, i, z)) for i, z in product(range(n), (0, 1)))
        for table in product(range(2), repeat=4):
            for state in (0, 1):
                target = fold(v, table, state)
                for y in faults:
                    self.assertEqual(fold(y, table, state), target)

    def test_small_shift(self):
        for shift in (0, 11):
            self.assertEqual(reduced(controls(1, raw(1), 1), shift),
                             (26857-shift, 26858-shift))
            self.assertEqual(reduced(controls(1, raw(1, 0), 1), shift), (None, None))


if __name__ == "__main__":
    unittest.main()
