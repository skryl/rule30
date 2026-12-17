from itertools import product
from unittest import TestCase

from research.double_relay.study_return.double_relay_return import ALARM, SITE, inspect, lane, location, replay, seed
from research.double_relay.split.double_relay_split import seed as split_seed
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


def expected(x, y):
    pc = "first"
    while pc != "halt":
        yield pc, x, y
        if pc in ("first", "odd", "even"):
            positive, zero = {
                "first": ("second", "last"),
                "odd": ("even", "drain"),
                "even": ("bump", "drain"),
            }[pc]
            pc, x = (positive, x-1) if x else (zero, 0)
        elif pc == "bump":
            pc, y = "odd", y+1
        elif pc == "second":
            pc, y = ("first", y-1) if y else ("bump", 0)
        elif pc == "last":
            pc = "halt"
        elif pc == "drain":
            pc, y = ("drain", y-1) if y else ("halt", 0)


class ReturnTest(TestCase):
    def test_linear_encoder(self):
        for x, y in ((0, 0), (1, 4), (2, 2), (6, 0)):
            ref, row = split_seed(x, y), seed(x, y)
            self.assertEqual(row.start, -65-512*x-2048*y)
            self.assertEqual(len(row.data), 136+1536*x+2560*y)
            self.assertEqual((row.left, row.right), ("10", "0"))
            self.assertEqual([i for i in range(row.start-5, row.start+len(row.data)+5)
                              if row[i] != ref[i]], [-64-512*x, lane(x)+512*y])

    def test_three_loops(self):
        for x, y in (*product(range(3), repeat=2), (1, 7), (8, 1), (6, 2)):
            result = replay(x, y, capacity=9, backend="python")
            self.assertEqual([v[1:] for v in result.live], list(expected(x, y)))
            self.assertEqual(result.first, 512*x+(11 if x < y else 73))
            self.assertEqual([v.y for v in result.live if v.pc == "drain"],
                             list(range((x-y+1)//2, -1, -1)) if x > y else [])

    def test_live_redistribution(self):
        before = replay(10, 2, backend="python")
        after = replay(10, 2, edit=(2, 2), backend="python")
        self.assertEqual(after.flip, (1536, 1556))
        self.assertEqual(next(v for v in before.live if v.tick == 1536), (1536, "even", 6, 1))
        self.assertEqual(next(v for v in after.live if v.tick == 1536), (1536, "even", 2, 5))
        self.assertEqual(next(v for v in before.live if v.pc == "drain"), (3088, "drain", 0, 4))
        self.assertEqual(next(v for v in after.live if v.pc == "drain"), (2064, "drain", 0, 6))
        self.assertEqual(before.first, 5193)
        self.assertEqual(after.first, 5193)

    def test_odd_redistribution(self):
        for q, s in ((1, 0), (1, 3), (2, 1), (3, 1), (4, 0)):
            result = replay(6, 1, edit=(q, s), backend="python")
            test = next(v for v in result.live if v.tick == result.flip[0])
            self.assertEqual((test.x, test.y), (s, (q+1)//2+5-q-s))
            self.assertEqual([v.y for v in result.live if v.pc == "drain"],
                             list(range((q+s+1)//2+5-q-s, -1, -1)))
            self.assertEqual(result.first, 3145)

    def test_branch_bit_and_write(self):
        row = seed(7, 1)
        flip = location(7, 1, 2, 0)
        at, site = flip
        windows = [(at+2, site+2, 1), (at+34, 512+32, 2)]
        _, plain = sample(row, windows, backend="python")
        _, changed = sample(row, windows, backend="python", flip=flip)
        self.assertEqual(plain, ["0", "10"])
        self.assertEqual(changed, ["1", "01"])
        value = replay(7, 1, edit=(2, 0), backend="python")
        self.assertEqual(next(v for v in value.live if v.pc == "drain").y, 5)

    def test_stationary_zero_and_override(self):
        x, y = 7, 2
        result = replay(x, y, backend="python")
        row = seed(x, y)
        for t, pc, _, count in result.live:
            if pc != "drain":
                continue
            windows = [(t, -48, 1), (t+1, -47, 1)]
            _, bits = sample(row, windows, backend="python")
            self.assertEqual(bits, ["1", "0"] if count else ["0", "1"])
            if count:
                flip = (t, -48)
                _, edited = sample(row, windows, backend="python", flip=flip)
                self.assertEqual(edited[1], "1")
                _, hit = first(row, ALARM, result.first, site=SITE, flip=flip, backend="python")
                self.assertEqual(hit, t+57)
                self.assertLess(hit, result.first)

    def test_shorter_live_countdown(self):
        row = seed(7, 2)
        # At the first drain p=5. A new p=2 mark substitutes the count 1.
        at = 512*2+256*5+16
        flip = (at, -48-256*2)
        _, (word,) = sample(row, [(at+512, -4096, 8193)], backend="python", flip=flip)
        self.assertEqual(inspect(Row(word, -4096), 7, 4000), ("drain", 0, 0))
        _, hit = first(row, ALARM, at+600, site=SITE, backend="python", flip=flip)
        self.assertEqual(hit, at+512+57)

    def test_invalid(self):
        for x, y, k in ((1, 0, 0), (0, -1, 3), (0.5, 1, 2)):
            with self.assertRaises(ValueError):
                seed(x, y, capacity=k)
        for edit in ((0, 0), (2, 0), (1, 1), (1, -1)):
            with self.assertRaises(ValueError):
                replay(4, 2, edit=edit)
        with self.assertRaises(ValueError):
            inspect(seed(1, 0), 1, 0)
