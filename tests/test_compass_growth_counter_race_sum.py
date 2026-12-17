import unittest

from research.compass_growth.counter_race_cancel.compass_growth_counter_race_cancel import meet
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import visit
from research.compass_growth.counter_race_sum.compass_growth_counter_race_sum import (
    borrow_alarm, check, contacts, deleted, encode, family, receive, replay, source,
)
from research.two_ray.overview.two_ray import State, validate


class TestSum(unittest.TestCase):
    def test_source(self):
        for p in (0, 1, 13):
            pcs, table = source(p)
            validate(table, State(0, 0, 0))
            self.assertEqual(len(pcs), len(set(pcs)))
            for i, pc in enumerate(pcs):
                if pc[0] == "tune":
                    self.assertEqual(table[i][0], "decY" if pc[1] else "incY")

    def test_raw_schedule(self):
        for y in (0, 1, 12, 13, 123, 169, family(0, 3), family(5, 10)):
            slots = list(contacts(y))
            self.assertEqual(slots[0], 2+y)
            acc, q = y % 13, y // 13
            for i, n in enumerate(slots):
                self.assertEqual((n-2) % 13, acc % 13)
                if i+1 < len(slots):
                    self.assertEqual(slots[i+1]-n, 14*q+39)
                    acc += q % 13
                    q //= 13
            self.assertEqual(q, 0)

    def test_split_and_comparison(self):
        a, b, c = encode(1, 0, 123), encode(1, 2, 123), encode(1, 2, 67)
        self.assertEqual(a.start, b.start)
        self.assertEqual(a.data[:-a.start], b.data[:-b.start])
        self.assertEqual(b.data[-b.start:], c.data[-c.start:])
        self.assertEqual(check(1, 0, 123, a).first, meet(0)+23)
        self.assertEqual(check(1, 2, 123, b).first, meet(1)+34)

    def test_first_report_from_sum(self):
        for y in (0, 1, 2, 13, 15, 26, 67, 123, 145, 169):
            result = replay(0, 0, y)
            # Independent arithmetic criterion. The reader never sees it.
            acc, q = 0, y
            expected = None
            for n in contacts(y):
                q, d = divmod(q, 13)
                acc = (acc+d) % 13
                if acc in (1, 3, 7, 8, 11, 12):
                    expected = visit(0, n)+20
                    break
            self.assertEqual(result.first, expected)
            self.assertEqual(result.pc, ("bonus",) if expected is None else ("stop",))
        self.assertEqual(replay(0, 0, 67).first, 2402)

    def test_same_with_padding_and_archive(self):
        for y in (2, 15, 67, 123):
            recent = replay(0, 0, y)
            self.assertEqual(replay(0, 0, y, archive=True), recent)
            self.assertEqual(replay(0, 0, y, full=True, archive=True), recent)

    def test_both_corrections(self):
        result = replay(0, 0, family(0, 1), archive=True)
        corrections = [e.pc[1:] for e in result.events if e.pc[0] == "tune"]
        self.assertEqual(corrections, [(False, 2), (False, 1)]+[(True, j) for j in range(7, 0, -1)])
        stops = [e.tick for e in result.events if e.next_pc[0] == "boot"]
        self.assertEqual(stops, [17771, 36834, 38649])
        self.assertIsNone(result.first)
        self.assertEqual(len(result.events), 2106)

    def test_direction(self):
        row = encode(0, 0, 123)
        out = check(0, 0, 123, row)
        earlier = next(e for e in out.events if e.pc == ("refill", 6, 4))
        self.assertEqual(earlier.read.balance, 5)
        self.assertEqual(earlier.next_pc, ("give", 6, 4))
        self.assertEqual(deleted(0, row, earlier), (("tune", False, 6),)*2)
        true_end = next(e for e in out.events if e.pc == ("refill", 6, 9))
        self.assertEqual(true_end.next_pc, ("tune", True, 7))
        self.assertIsNone(out.first)
        for item in out.events:
            if item.pc[:2] == ("tune", True):
                alt = borrow_alarm(0, row, item)
                self.assertEqual(alt.first, item.tick+3)
                self.assertEqual(alt.events[-1].next_pc, ("stop",))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            encode(0, 0, -1)
        with self.assertRaises(ValueError):
            receive(0, 0)
        with self.assertRaises(ValueError):
            family(5, -1)
