import itertools
import unittest

from research.quick_stop.binary.quick_stop_binary import (
    CHANGES, DATES, GAPS, PROGRAM, STRIP, age, bits, body, commands,
    decode, encode, replay, tap,
)
from research.quick_stop.free.quick_stop_free import EARLY, raw


class BinaryClock(unittest.TestCase):
    def test_age(self):
        for n in range(7):
            for w in itertools.product("01", repeat=n):
                w = "".join(w)
                for k in range(6):
                    x = age(k, w)
                    self.assertEqual(x % (2 << k), 1 << k)
                    if w:
                        b, v = w[0], w[1:]
                        u = PROGRAM.rules[k % 2] if b == "1" else ""
                        cost = ((3-2*int(b)) << k) + (body(u) << (k+n+1))
                        self.assertEqual(x+cost, age(k+1, v+u))
        words = ("".join(v) for n in range(8) for v in itertools.product("01", repeat=n))
        self.assertEqual({body(w) for w in words}, set(range(255)))

    def test_taps(self):
        self.assertEqual(len({bits(w) for w in DATES}), 13)
        for w in DATES:
            x = encode(w)
            self.assertEqual((x.start, len(x.data), len(x.left), x.right), (-4, 101, 143, "0"))
            self.assertEqual(sum(x[j+1] << j for j in range(59)), STRIP)
            self.assertEqual(decode(x), w)
            sites = [60+tap(bits(w), j+1) for j in range(5)]
            self.assertEqual(sites, [93, 92, 90, 89, 87])
            for j, b in enumerate(w):
                self.assertEqual(x[sites[j]], int(b))

    def test_singletons(self):
        for w in DATES:
            for j in (1, 3, 4):
                if j < len(w):
                    v = w[:j]+str(1-int(w[j]))+w[j+1:]
                    x, y = encode(w), encode(v)
                    self.assertEqual([i for i in range(-4, 97) if x[i] != y[i]],
                                     [{1: 92, 3: 89, 4: 87}[j]])

    def test_earlier_misses(self):
        for w, date in DATES.items():
            if date is not None:
                path = commands(w)
                self.assertEqual([c.marked for c in path], [False]*4+[True])
                self.assertEqual([c.phase for c in path], [0, 1, 0, 1, 0])
            self.assertEqual(replay(w, backend="python").stop, date)
        for w in ("00010", "01000", "01010"):
            path = commands(w)
            self.assertEqual(path[-1].phase, 1)
            self.assertTrue(path[-1].tape.startswith("1"))
            self.assertFalse(any(u.marked for u in path))

    def test_generated(self):
        def history(w):
            return [(u.tape, u.tick, u.site) for u in commands(w)]
        self.assertEqual(history("0001"), [("0001", 0, 93), ("001", 3, 95),
                         ("01", 9, 99), ("1", 21, 110), ("10", 157, 244)])
        self.assertEqual(history("0100"), [("0100", 0, 93), ("100", 3, 95),
                         ("0010", 133, 223), ("010", 145, 234), ("10", 169, 256)])
        self.assertEqual(history("0101")[-1], ("1010", 665, 752))

    def test_interventions(self):
        self.assertEqual(len(GAPS), 5)
        for w, choices in CHANGES.items():
            for edit in choices:
                expected = DATES[w] if edit == "late" else None
                self.assertEqual(replay(w, edit=edit).stop, expected)

    def test_oscillator(self):
        for w, date in DATES.items():
            beat = "".join(v[3] for v in raw(encode(w), 150)[1])
            self.assertEqual(beat[:date], (EARLY*150)[:date])
            if date is not None:
                self.assertEqual(beat[date-4:date+1], "11101")
                self.assertEqual(beat[date-11], "0")

    def test_bad_input(self):
        for w in ("0", "11", "001", "1100", "0002", "000000"):
            with self.assertRaises(ValueError):
                replay(w)
        with self.assertRaises(ValueError):
            age(-1, "")
        with self.assertRaises(ValueError):
            replay("0000", edit="writer")
        with self.assertRaises(ValueError):
            replay("0001", cycles=2)


if __name__ == "__main__":
    unittest.main()
