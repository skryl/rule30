from itertools import product
from unittest import TestCase

from research.compass_bell.batch.compass_bell_batch import decode, encode, packet, parse, replay, schedule, source
from research.general.rule30.rule30 import words


class TestBatch(TestCase):
    def test_grammar(self):
        for xs in ((), (("", ""),), (("0", "1"), ("", "0010"), ("10011", ""))):
            self.assertEqual(parse(packet(xs)), xs)
        for bad in ("0", "000000", "000010", "000001", "000010000010",
                    "000100000001", "011010", "0000100000010", "x"):
            with self.assertRaises(ValueError):
                schedule(bad)
        for q in ("100", "001010", "010000", "0100011"):
            with self.assertRaises(AssertionError):
                decode(q)

    def test_two_records(self):
        fields = tuple(words(2))
        for a, b, c, d in product(fields, repeat=4):
            xs = ((a, b), (c, d))
            w = packet(xs)
            self.assertEqual(parse(w), xs)
            t, gens = source(w)
            counts = tuple((u.count("1"), v.count("1")) for u, v in xs)
            self.assertEqual(gens[0], (len(w), counts))
            self.assertEqual(t is not None, any(m != n for m, n in counts))
            j = 0
            first = None
            for x, y, size in schedule(w):
                j += size
                if first is None and x != y:
                    first = j-1
            self.assertEqual(t, first)

    def test_deep(self):
        xs = (("101", "11"), ("1111", "0000"))
        result = replay(packet(xs))
        self.assertEqual((result.mark, result.first), (176, 17601))
        self.assertEqual(result.generations, (
            (102, ((2, 2), (4, 0))),
            (138, ((1, 1), (2, 0))),
            (162, ((0, 0), (1, 0)))))
        self.assertEqual([r.output for r in result.readings], [0]*6+[1])
        self.assertEqual(result.readings[3].meet, 14896)

    def test_shift_and_silence(self):
        first = packet((("1", "0"), ("000", "111")))
        self.assertEqual(len(schedule(first)), 5)
        self.assertEqual(replay(first).first, 8001)
        equal = packet((("101", "11"), ("1111", "1111")))
        r = replay(equal)
        self.assertEqual(r.generations[-1], (198, ((0, 0), (0, 0))))
        self.assertEqual((r.mark, r.first), (None, None))
        self.assertEqual(len(r.readings), 7)
        self.assertEqual(replay("").first, None)

    def test_full_cone(self):
        w = packet((("", ""), ("0", "1")))
        a = replay(w, "python", full=True)
        b = replay(w)
        self.assertEqual((a.first, a.readings), (b.first, b.readings))
        self.assertEqual(a.first, 5001)
        row = encode(w)
        self.assertEqual(row.start, 1-155*(10*sum(p.pad for p in schedule(w))+6))
        self.assertEqual((len(row.left), row.right), (155, "0"))
        self.assertEqual(encode(packet((("10", "10"),))), encode(packet((("01", "10"),))))
