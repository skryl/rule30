from itertools import product
from unittest import TestCase

from research.double_relay.drift.double_relay_drift import inspect, replay, switch, threshold
from research.double_relay.split.double_relay_split import seed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def expected(x, y):
    pc = "first"
    while pc not in ("spin", "halt"):
        yield pc, x, y
        if pc in ("first", "odd", "even"):
            positive, zero = {
                "first": ("second", "last"),
                "odd": ("even", "spin"),
                "even": ("bump", "spin"),
            }[pc]
            pc, x = (positive, x-1) if x else (zero, 0)
        elif pc == "bump":
            pc, y = "odd", y+1
        elif pc == "second":
            pc, y = ("first", y-1) if y else ("bump", 0)
        elif pc == "last":
            pc, y = ("halt", y-1) if y else ("spin", 0)


class DriftTest(TestCase):
    def test_program(self):
        for x, y in (*product(range(3), repeat=2), (4, 2), (6, 1), (1, 5), (13, 2)):
            result = replay(x, y, tail="1011011"*65, quiet=150, backend="python")
            self.assertEqual([o[1:] for o in result.live], list(expected(x, y)))
            self.assertEqual(result.first, 512*x+7 if x < y else None)
            self.assertEqual(result.raw, tuple(((q+1)//2) % 4 for q in range(x-y+1)))
            if x >= y:
                self.assertEqual(result.live[-1].y, (x-y+1)//2)

    def test_thresholds(self):
        self.assertEqual([threshold(q) for q in range(8)], [48, 139, 244, 343, 444, 543, 624, 719])
        for q in range(10):
            self.assertLess(threshold(q)+1, threshold(q+1))
            self.assertLessEqual(threshold(q), 256*q+52)

    def test_clock_free_reader(self):
        # Only the physical row and one fixed spatial bound reach inspect.
        x, y = 8, 2
        row = seed(x, y)
        ticks = [512*y+256*q for q in reversed(range(x-y+1))]
        _, words = sample(row, [(t, -36, 512*x+58) for t in sorted(ticks)], backend="python")
        for q in (4, 0, 6, 3, 1, 5, 2):
            observed = inspect(Row(words[q], -36), 512*x)
            label = "first" if not q else ("odd" if q % 2 else "even")
            self.assertEqual(observed, (label, x-y-q, (q+1)//2))

    def test_physical_writes(self):
        for q in range(0, 11, 2):
            change = switch(13, 2, q, backend="python")
            self.assertEqual(change, (1024+256*q, 20+256*q, 0, 1,
                                      (q//2+1) % 4, (q//2) % 4, (q//2+1) % 4))

    def test_live_shortening(self):
        x, y = 11, 2
        original = replay(x, y, backend="python")
        for q, s in ((0, 0), (0, 2), (1, 3), (2, 0), (4, 1), (7, 1)):
            result = replay(x, y, edit=(q, s), backend="python")
            before = 512*y+256*q
            self.assertEqual([o for o in original.live if o.tick < before],
                             [o for o in result.live if o.tick < before])
            self.assertEqual(next(o.x for o in result.live if o.tick == before), s)
            self.assertEqual(result.live[-1].x, 0)
            self.assertEqual(result.live[-1].y, (q+s+1)//2)
            self.assertIsNone(result.first)

    def test_unbounded_difference_family(self):
        for m in (1, 3, 7):
            x = 5+2*m
            a = replay(x, 3, backend="python")
            b = replay(x, 3, edit=(2, 0), backend="python")
            self.assertEqual(a.live[-1].y-b.live[-1].y, m)
            self.assertEqual((a.raw[-1]-b.raw[-1]) % 4, m % 4)

    def test_invalid(self):
        for q, s in ((-1, 0), (0, 2), (2, 0), (1, -1)):
            with self.assertRaises(ValueError):
                replay(4, 2, edit=(q, s))
        with self.assertRaises(ValueError):
            switch(4, 0, 1)
        with self.assertRaises(ValueError):
            threshold(-1)
        with self.assertRaises(ValueError):
            inspect(seed(0, 0), 0)
