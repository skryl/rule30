from itertools import product
import unittest

from research.track.crossed.track_crossed import DATES, diagnostic, install, location, replay
from research.track.signal.track_signal import encode


class CrossedTests(unittest.TestCase):
    def test_layout(self):
        a, b = install("0"*9), install("1"*9)
        self.assertEqual(len(a.data), 2464+9960*9)
        self.assertEqual({j for j, (u, v) in enumerate(zip(a.data, b.data)) if u != v},
                         {location(i, r) for i in range(9) for r in (2, 3)})
        self.assertEqual((location(2, 3), location(6, 3)), (790, 1623))
        self.assertEqual((a[-1], a[len(a.data)]), (0, 0))

    def test_both_letters(self):
        for a, b, fill in product("01", repeat=3):
            w = fill*2+a+fill*3+b+fill*2
            steps = replay(w, backend="python")
            self.assertEqual(tuple(r.tick for r in steps), DATES)
            emitted = (a+b).replace("1", "11")
            self.assertEqual(steps[4].tape, encode(emitted))
            self.assertEqual(len(steps[5].tape), 12*len(emitted))
            self.assertEqual(steps[6].tape, encode(emitted[::2]))

    def test_independent_changes(self):
        for x, y in product(range(5), repeat=2):
            stored, four = diagnostic(x, y, backend="python")
            u = [str(int(v > 0))+"1"*(v == 1) for v in (x, y)]
            v = "".join(u)[::2]
            z = "".join("10" if a == "0" else "01" for a in v)
            self.assertEqual(four, z.ljust(4, "0"))
            self.assertEqual(stored[-1], f"{int(x == 1)}{int(y == 1)}")
        self.assertEqual(diagnostic(1, 0, backend="python")[1], "0110")
        self.assertEqual(diagnostic(4, 0, backend="python")[1], "0100")

    def test_longer_prefix(self):
        # A later slot adds an X0 after the pair's own contribution.
        earlier = replay("0"*9, backend="python")
        later = replay("0"*13, backend="python")
        self.assertEqual(later[-1].tape, earlier[-1].tape)
        self.assertEqual(len(later[-1].tape), 8)
        self.assertEqual(later[4].tape, encode("000"))

    def test_preconditions(self):
        for w in ("", "0"*5, "0"*10):
            with self.assertRaises(ValueError):
                replay(w)
        with self.assertRaises(ValueError):
            diagnostic(5, 0)


if __name__ == "__main__":
    unittest.main()
