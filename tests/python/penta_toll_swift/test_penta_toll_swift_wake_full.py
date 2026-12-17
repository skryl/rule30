import unittest
from itertools import product

from research.general.orbits.orbits import sample
from research.penta_toll_swift.wake_full.penta_toll_swift_wake_full import (
    alarm, path, replay, rows, seed, time,
)


WORDS = tuple(f"{i:03b}" for i in range(8))


class FullTests(unittest.TestCase):
    def test_seed(self):
        self.assertEqual(seed("100").data, "11001101000000001")
        self.assertEqual(seed("010").data, "10100011000000001")
        self.assertEqual(seed("001").data, "10010001000000001")
        for w in WORDS:
            self.assertEqual((seed(w)[-1], seed(w)[17]), (0, 0))

    def test_full_addition(self):
        for w in WORDS:
            answer = w.count("1")
            out = replay(w, 258)
            self.assertEqual(len(out.outputs), 28)
            for n, reading in enumerate(out.outputs):
                self.assertEqual(reading.tick, time(n))
                self.assertEqual(reading.guard, 0)
                self.assertEqual(2*reading.carry+reading.total, answer)
                self.assertEqual(reading.joined, reading.carry ^ reading.total)

    def test_complete_alarms(self):
        for w in WORDS:
            out = replay(w, 260)
            first = 6 if w in ("011", "101") else 14
            self.assertEqual(out.carry, list(range(first, 261, 8)) if w.count("1") >= 2 else [])
            self.assertEqual(out.three, list(range(34, 261, 8)) if w == "111" else [])
            self.assertEqual(out.carry_once, [14] if w.count("1") >= 2 else [])
            self.assertEqual(out.three_once, [34] if w == "111" else [])

    def test_direct_cones(self):
        through = 96
        for w in WORDS:
            out = replay(w, through)
            for i, (single, three) in enumerate(product((False, True), repeat=2)):
                windows = [(t, path(t, three, single)-2, 3) for t in range(through+1)]
                _, values = sample(seed(w), windows, backend="python")
                dates = [t for t in range(1, through+1)
                         if alarm(values[t-1], values[t], three)]
                self.assertEqual(dates, out[i+1])

    def test_one_cell(self):
        a, b = (list(rows(w, 4)) for w in ("110", "111"))
        self.assertEqual(a[0] ^ b[0], 1 << 3)
        self.assertEqual(a[1] ^ b[1], 1 << 5)
        self.assertEqual(list(rows("110", 123, (1, 5), 90))[1:],
                         list(rows("111", 123, width=90))[1:])

    def test_reversal(self):
        for w in WORDS:
            normal = replay(w, 122)
            for n in (0, 1, 5, 8):
                s = time(n)
                edited = replay(w, 122, (s, 27))
                self.assertEqual([t for t in edited.three if t > s],
                                 [s+1] if w.count("1") == 2 else [])
                self.assertEqual(edited.outputs[n].joined ^ normal.outputs[n].joined, 1)
                for r in edited.outputs[n+1:]:
                    self.assertEqual((r.carry, r.guard, r.total), (w.count("1")//2, 0, 0))
                self.assertEqual(edited.carry, normal.carry)

    def test_same_future(self):
        for n in (0, 3, 6):
            s = time(n)
            y = list(rows("111", 198, (s, 27)))
            z = list(rows("110", 198))
            self.assertNotEqual(y[s+1], z[s+1])
            self.assertEqual(y[s+2:], z[s+2:])

    def test_speed(self):
        for three in (False, True):
            for t in range(300):
                self.assertIn(path(t+1, three)-path(t, three), (-2, -1, 0))
                self.assertIn(path(t+1, three, True)-path(t, three, True), (-1, 0))

    def test_invalid(self):
        for bad in ["1", "0011", "00x"]:
            with self.assertRaises(ValueError):
                seed(bad)
        for fn in (path, time):
            with self.assertRaises(ValueError):
                fn(-1)
        with self.assertRaises(ValueError):
            replay("000", 20, (21, 27))


if __name__ == "__main__":
    unittest.main()
