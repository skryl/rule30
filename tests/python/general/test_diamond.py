"""Each check runs the ordinary Rule 30 update directly."""

from itertools import product
from unittest import TestCase

from research.general.diamond.diamond import (IDLE, TICKS, WIDTH, advance, cell, encode, parse,
                     replay, set_cell, subtract)


class TestDiamond(TestCase):
    def test_raw_sites(self):
        pairs = [(1, 1), (0, 1), (0, 0), (1, 0)]
        row, j = encode(pairs, 0)
        self.assertEqual(row ^ encode(pairs, 1)[0], 1 << (j+73))
        for k in range(len(pairs)):
            for target, offset in enumerate((89, 1)):
                edited = [list(d) for d in pairs]
                edited[k][target] ^= 1
                other, _ = encode(edited, 0)
                self.assertEqual(row ^ other, 1 << (j-WIDTH*k-offset))

    def test_two_sites_again(self):
        pairs = [(0, 1), (1, 1), (0, 0), (1, 0)]
        for k in range(len(pairs)):
            altered = pairs.copy()
            altered[k] = tuple(1-x for x in altered[k])
            row, j = encode(pairs, 1)
            mask = (1 << (j-WIDTH*k-89)) | (1 << (j-WIDTH*k-1))
            other = encode(altered, 1)[0]
            for t in (0, TICKS*k, TICKS*k+48):
                self.assertEqual(advance(row, t) ^ advance(other, t), mask)

    def test_ordinary(self):
        for c, a, b in product(range(2), repeat=3):
            e = next(replay([(a, b)], c))
            self.assertEqual(e.result, (1-a) & b if c else a)
            self.assertEqual(e.target, a ^ (c & (1-e.high)))
            self.assertEqual(e.returned, 1-e.target)

    def test_both_assignments(self):
        for c, a, b, u, v, z in product(range(2), repeat=6):
            events = list(replay([(a, b), (1, 1), (0, 0), IDLE], c,
                                 replace=(0, u, v), post=(0, z)))
            self.assertEqual(events[0].target, u ^ (c & (1-v)))
            self.assertEqual(events[0].result, ((1-u) & z if c else u))
            self.assertEqual(events[1].controller, events[0].result)
            self.assertEqual(events[2].controller, 1-events[0].result)
            self.assertEqual(events[3].controller, 0)

    def test_every_digit(self):
        for n in range(1, 6):
            for value, c in product(range(1 << n), range(2)):
                word = format(value, f"0{n}b")
                result, borrow = subtract(word, c)
                self.assertEqual(len(result), n)
                self.assertEqual(int(result, 2), (value-c) % (1 << n))
                self.assertEqual(borrow, value < c)

    def test_first_one(self):
        for i in range(6):
            events = list(replay(parse('11011' + '0'*i)))
            self.assertEqual([e.stage for e in events if e.target], [i])
            for e in events:
                self.assertEqual(e.result, e.high & e.controller)
                self.assertEqual(e.old_high ^ e.high, e.stage <= i)

    def test_one_change(self):
        for i, bit in product(range(4), range(2)):
            pairs = [IDLE]*8
            high = list(replay(pairs, replace=(i, 0, bit)))
            low = list(replay(pairs, post=(i, bit)))
            pairs[i] = (0, bit)
            raw = list(replay(pairs))
            self.assertEqual(raw[i].target, 1-bit)
            self.assertEqual(high[i].returned, bit)
            self.assertEqual(high[i+1:], raw[i+1:])
            self.assertEqual(low[i+1:], raw[i+1:])
            for e in raw[i+1:]:
                self.assertEqual((e.old_high, e.high, e.controller), (0, bit, bit))

    def test_batch(self):
        before = [(0, 0), (0, 1), (1, 1), (0, 1), (1, 1)]
        after = [(1, 1), (0, 0), (0, 1), (1, 0), (1, 1)]
        row, j = encode(before, 1)
        for i, ((a, b), (u, v)) in enumerate(zip(before, after)):
            row = advance(row, 48)
            row ^= ((a ^ u) << (j-89)) | ((b ^ v) << (j-1))
            other = encode(after[:i+1]+before[i+1:], 1)[0]
            self.assertEqual(advance(other, TICKS*i+48), row)
            row = advance(row, 240)
            j -= WIDTH
        self.assertEqual(row, advance(encode(after)[0], TICKS*len(before)))

    def test_site_replay(self):
        row, j = encode(parse("0011000"))
        self.assertEqual(cell(row, j+73), 1)
        self.assertEqual(set_cell(row, j+73, 0), encode(parse("0011000"), 0)[0])
        for word in ('', '01x', '2222'):
            with self.assertRaises(ValueError):
                parse(word)
        with self.assertRaises(ValueError):
            list(replay([IDLE], post=(1, 1)))
