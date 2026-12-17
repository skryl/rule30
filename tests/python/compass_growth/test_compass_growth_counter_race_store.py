import unittest

from research.compass_growth.counter_race_cancel.compass_growth_counter_race_cancel import meet
from research.compass_growth.counter_race_division.compass_growth_counter_race_division import labels, plan as pair_plan
from research.compass_growth.counter_race_reader.compass_growth_counter_race_reader import decode as local_decode
from research.compass_growth.counter_race_division.compass_growth_counter_race_division import encode as pair_encode
from research.compass_growth.counter_race_store.compass_growth_counter_race_store import (
    decode, encode, history, inspect, intervene, plan, replay,
)
from research.general.orbits.orbits import sample


class TestStore(unittest.TestCase):
    def test_reduced_layout(self):
        for y in (0, 1, 12, 13, 26, 169, 170, 13**6, 2*13**7):
            contacts = list(plan(y))
            older = list(pair_plan(y))
            self.assertEqual(contacts, older[::2])
            self.assertEqual(2*len(contacts)-1, len(older))

    def test_race(self):
        for p, x, y in ((0, 0, 0), (1, 0, 26), (0, 4, 13), (1, 1, 1), (1, 1, 2)):
            seen = replay(p, x, y)
            expected = meet(x)+23 if x < p else meet(p)+34 if x > p else (
                meet(p)+188 if y == 1 else None)
            self.assertEqual(seen.first, expected)
            self.assertEqual(seen.pc, labels(p)[5 if expected is None else 6])

    def test_split_input(self):
        a, b, c = encode(1, 0, 15), encode(1, 2, 15), encode(1, 2, 18)
        self.assertEqual(a.start, b.start)
        self.assertEqual(a.data[:-a.start], b.data[:-b.start])
        self.assertEqual(b.data[-b.start:], c.data[-c.start:])

    def test_present_suffix(self):
        row = encode(0, 0, 26)
        seen = decode(0, row)
        self.assertEqual([r.read.balance for r in seen.refills], [2, 1, 0, 0])
        self.assertEqual([r.read.cursor for r in seen.refills], [0, 1, 2, 0])
        for ref in seen.refills:
            self.assertEqual(ref.pins, 8)
            self.assertEqual(inspect(0, ref.suffix), ref.read)
            d = history(ref.suffix)
            queries = [(t, 6, 1) for t in range(ref.tick+1)]
            _, expected = sample(row, queries, "python")
            self.assertEqual(list(d[:ref.tick+1]), list(map(int, reversed(expected))))

    def test_same_instructions(self):
        for y in (13, 15, 17, 18, 19, 22, 23, 26):
            seen = replay(0, 0, y)
            original, first = local_decode(0, pair_encode(0, 0, y))
            self.assertEqual(seen.first, first)
            self.assertEqual((seen.pc, seen.tick), (original.pc, original.tick))
            self.assertEqual(
                [(e.tick, e.pc, e.next_pc, e.delay) for e in seen.events],
                [(e.tick, e.pc, e.next_pc, e.delay) for e in original.events])
            self.assertEqual(seen.refills[0].read.digit, y % 13)
            self.assertTrue(all(r.pins == 8 for r in seen.refills))

    def test_later_credit(self):
        seen = replay(1, 1, 169)
        self.assertEqual(seen.first, 5625)
        self.assertEqual([r.read.balance for r in seen.refills],
                         list(range(13, -1, -1))+[1, 0])
        self.assertTrue(all(r.read.debit == bool(r.read.balance) for r in seen.refills))

    def test_two_interventions(self):
        row = encode(0, 0, 26)
        seen = decode(0, row)
        self.assertIsNone(seen.first)
        for ref in seen.refills:
            for j in range(ref.read.balance):
                e = intervene(0, row, ref, j)
                self.assertEqual(6+e.tick-e.written, e.ray)
                self.assertFalse(e.at_write.debit)
                self.assertFalse(e.at_ray.debit)
                self.assertFalse(e.at_write.credits)
                self.assertFalse(e.at_ray.credits)
                if e.written == 579:
                    self.assertEqual(e.alarm, 620)
        with self.assertRaises(ValueError):
            intervene(0, row, seen.refills[2])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            encode(0, 0, -1)
        with self.assertRaises(ValueError):
            history(0)
        with self.assertRaises(ValueError):
            inspect(-1, 1)
