import unittest

from research.compass_queue.overview.compass_queue import body
from research.general.rule30.rule30 import Program, words
from research.queue_dial.glint.queue_dial_glint import (
    Bank, Reader, Visit, locate, observe, replay, seed,
)


class Glint(unittest.TestCase):
    def test_first_difference_on_literal_cones(self):
        for w in ("", "1", "00", "11"):
            row = seed(w, -23)
            _, r = locate(row)
            bank = Bank(row)
            lo, hi = row.start-80, r+80
            field = list(row.cone(lo, hi, 80))
            seen = set()
            for t in range(1, 81):
                def at(z):
                    return field[t][r+t-z-lo]

                chosen = next(z for z in range(hi-lo+1) if at(z) != row[r-z])
                i, z, fresh = bank.scan(at)
                self.assertEqual((i, z, fresh),
                                 (sum(k < chosen for k in seen), chosen, chosen not in seen))
                for full in (False, True):
                    frozen = bank.freeze(at, z, full)
                    self.assertEqual(frozen, [(k, at(k)) for k in sorted(seen)
                                              if full or k < z])
                if fresh:
                    bank.marks.append(z)
                    seen.add(z)
            self.assertEqual(bank.work.extension, max(seen)+1)

    def test_return_masks(self):
        row = seed("0")
        _, bank, raw = observe(row, Program(("1",)), 130)
        # The tag receiver halts before tick 130. Continue the physical row
        # from the last full verified step to exercise longer waits.
        for t in range(max(raw)+1, 290):
            b = raw[t-1]
            raw[t] = b ^ ((b << 1) | (b << 2))
        for i in range(len(bank.marks)+1):
            for t in (0, 1, 3, 11, 19):
                saved = [(z, (raw[t] >> z) & 1) for z in bank.marks[:i]]
                hits = [d for d in range(1, 257)
                        if bank.matches(lambda z: (raw[t+d] >> z) & 1, saved)]
                self.assertEqual(hits, list(range(2**i, 257, 2**i)))

    def test_saved_bits_distinguish(self):
        row = seed("1", 9)
        bank = Bank(row)
        values = {body(w)+2: w for w in words(3) if w}
        fingerprints = set()
        bits = int(row.data, 2)
        for t in range(1, max(values)+1):
            bits ^= (bits << 1) | (bits << 2)

            def at(z):
                return (bits >> z) & 1

            i, z, fresh = bank.scan(at)
            if t in values:
                w = values[t]
                start = bank.work.snapshot
                frozen = bank.freeze(at, z, True)
                self.assertEqual(len(frozen), 3*len(w))
                self.assertEqual(bank.work.snapshot-start, max(0, 3*len(w)-i-1))
                key = tuple(b for _, b in frozen)
                self.assertNotIn(key, fingerprints)
                fingerprints.add(key)
            if fresh:
                bank.marks.append(z)

    def test_generated_low(self):
        _, trail, _, cost, rows = replay(Program(("0",)), "1", 150, -37)
        self.assertEqual(trail, [Visit(8, "1"), Visit(48, "0"), Visit(128, "halt")])
        self.assertEqual((rows, cost.snapshot), (129, 0))

    def test_both_orders(self):
        for rule, a, b, fresh in (("01", 432, 512, 1), ("10", 320, 384, 0)):
            _, trail, _, cost, rows = replay(Program((rule, "", "")), "1", 1050, 101)
            self.assertEqual(trail, [Visit(8, "1"), Visit(a, rule[0]),
                                     Visit(b, rule[1]), Visit(1024, "halt")])
            self.assertEqual((rows, cost.snapshot), (1025, fresh))

    def test_small_words_and_tables(self):
        for w in words(2):
            for rules in (("",), ("1",), ("0", ""), ("01", "0"), ("10", "1")):
                _, visits, marks, work, _ = replay(Program(rules), w, 1300, -5, stride=101)
                last = visits[-1]
                t = last.tick if last.answer == "halt" else 1300
                self.assertEqual(len(marks), t.bit_length())
                self.assertEqual(work.extension, marks[-1]+1)
                self.assertLessEqual(marks[-1], body(w)+2+2*t)
                self.assertLessEqual(work.bank, 2*t)
                self.assertLessEqual(work.comparison, 2*t)
                self.assertEqual(work.opening, body(w)//2+1)

    def test_no_numeric_date(self):
        # Drive the reader using only physical bit queries.
        row = seed("1", -53)
        r = Reader(row, Program(("1",)))
        bits = int(row.data, 2)
        trail = []
        for tick in range(1, 4097):
            bits ^= (bits << 1) | (bits << 2)
            result = r.advance(lambda z: (bits >> z) & 1)
            if result:
                trail.append(Visit(tick, result))
        self.assertEqual(trail, [Visit(8**k, "1") for k in range(1, 5)])
        self.assertEqual(r.bank.work.snapshot, 0)
