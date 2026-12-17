import itertools
import unittest

from research.quick_stop.four.quick_stop_four import (
    CHANGES, DATES, PROGRAM, STRIP, age, bits, commands, decode, encode,
    replay, tap,
)
from research.quick_stop.free.quick_stop_free import EARLY, raw


class FourClock(unittest.TestCase):
    def test_age(self):
        for n in range(6):
            for w in itertools.product("01", repeat=n):
                w = "".join(w)
                for k in range(5):
                    x = age(k, w)
                    self.assertEqual(x % 4**k, 0)
                    self.assertEqual(x // 4**k % 4, 1 if not w else 2+int(w[0]))
                    if w:
                        b, v = w[0], w[1:]
                        u = PROGRAM.rules[k % 2] if b == "1" else ""
                        cost = (2-int(b))*4**k + 4**(k+n)*(age(0, u)-1)
                        self.assertEqual(x+cost, age(k+1, v+u))

    def test_input(self):
        self.assertEqual(len({bits(w) for w in DATES}), 15)
        for w in DATES:
            x = encode(w)
            self.assertEqual((x.start, len(x.data), len(x.left), x.right), (-4, 90, 143, "0"))
            self.assertEqual(sum(x[j+1] << j for j in range(48)), STRIP)
            self.assertEqual(decode(x), w)
            for j, b in enumerate(w):
                self.assertEqual(x[49+tap(bits(w), 2*j)], int(b))

    def test_visits(self):
        def history(w):
            return [(u.tape, u.tick, u.site, u.marked) for u in commands(w)]
        self.assertEqual(history("01"), [
            ("01", 0, 82, False), ("1", 4, 83, False), ("10", 204, 280, True)])
        self.assertEqual(history("010"), [
            ("010", 0, 82, False), ("10", 4, 83, False),
            ("010", 780, 856, False), ("10", 844, 916, False)])
        self.assertEqual(history("001")[-1], ("1", 20, 96, True))
        self.assertEqual(history("011")[-1], ("110", 780, 856, True))

    def test_all(self):
        for w, date in DATES.items():
            self.assertEqual(replay(w, backend="python").stop, date)
        r = replay("01")
        self.assertEqual((r.trigger, r.operand, r.stop), (1584, 125, 1616))

    def test_edits(self):
        for w, choices in CHANGES.items():
            for edit in choices:
                expected = 912 if edit == "late" else 1616 if w == "11" else None
                self.assertEqual(replay(w, edit=edit).stop, expected)
        for u, v, i in (("11", "01", 82), ("01", "00", 79), ("011", "010", 76)):
            x, y = encode(u), encode(v)
            self.assertEqual([j for j in range(-4, 86) if x[j] != y[j]], [i])

    def test_oscillator(self):
        for w, date in DATES.items():
            beat = "".join(v[3] for v in raw(encode(w), 160)[1])
            self.assertEqual(beat[:date], (EARLY*160)[:date])
            if date is not None:
                self.assertEqual(beat[date-4:date+1], "11101")
                self.assertEqual(beat[date-11], "0")

    def test_bad_input(self):
        for w in ("0011", "2"):
            with self.assertRaises(ValueError):
                replay(w)
        with self.assertRaises(ValueError):
            age(-1, "")
        with self.assertRaises(ValueError):
            replay("001", edit="child")
        with self.assertRaises(ValueError):
            replay("1", cycles=2)


if __name__ == "__main__":
    unittest.main()
