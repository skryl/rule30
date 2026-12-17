from itertools import product
from unittest import TestCase

from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import (
    HIGH, PULSE, bead, control, convert, deposit, encode, guard, literal, parallel, spool,
)
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class TestDrift(TestCase):
    def test_passive_marker(self):
        for n in range(31):
            marker, drift = bead(n)
            self.assertEqual(drive((4,)*n, (marker,)), ((4,)*n, (1,)*drift+(0,)))
            for w in ((), (0, 1, 2, 3, 4), (4, 3, 2, 1, 0), (0,)*13):
                phases = (4,)*n+(1, 4)
                code = encode(n, w)
                self.assertLessEqual(len(code), 5*len(w)+4)
                self.assertEqual(drive(phases, code), (phases, w))

    def test_delayed_guards(self):
        for n in range(12):
            for k in range(4):
                w = guard(n, k)
                self.assertLessEqual(len(w), 13*max(1, n)**3)
                phases = (4,)*(2*n)
                self.assertEqual(drive(phases, w), (phases, (3,)*k))

    def test_two_directions(self):
        for n in range(4):
            flat = (4,)*n
            for s in product(range(5), repeat=n):
                self.assertEqual(drive(s, control(s)), (flat, ()))
                self.assertEqual(drive(flat, control(s, True)), (s, ()))

    def test_arbitrary_histories_and_continuation(self):
        for n in range(15):
            s = tuple((j*j+2*j+n) % 5 for j in range(n))
            t = tuple((3*j+n*n) % 5 for j in range(n))
            w = (1, 2, 3, 4, 0, 3, 0, 4)*3
            middle = deposit(n, w)
            self.assertEqual(drive((4,)*n, middle), ((4,)*n, w))
            blocks = (n+1)//2
            for part in (control(s), control(t, True)):
                self.assertLessEqual(len(part), 15*blocks**3)
            code = convert(s, t, w)
            price = 30 if n % 2 else 5
            self.assertLessEqual(len(code), 60*blocks**3+price*len(w))
            self.assertEqual(drive(s, code), (t, w))
        with self.assertRaisesRegex(ValueError, "equal"):
            convert((0,), (3, 1), ())

    def test_reserve(self):
        for n, length in ((0, 0), (1, 27), (2, 162), (4, 820), (8, 3430)):
            w = spool(n)
            self.assertEqual(len(w), length)
            self.assertLessEqual(len(w), 120*n**3)
            self.assertEqual(drive(PULSE*n, w), (HIGH*n, ()))
        with self.assertRaisesRegex(ValueError, "nonnegative"):
            spool(-1)

    def test_literal_binary(self):
        for n in (0, 1, 2, 4):
            ticks, left, right = literal(n, (0, 1, 2, 4), (4, 0, 1))
            self.assertGreater(ticks, 0)
            self.assertGreaterEqual(len(left), 4+2*n)
            self.assertGreaterEqual(len(right), 4*2**n-1)
        with self.assertRaisesRegex(ValueError, "alphabet"):
            literal(1, (), (2,))

    def test_parallel_raw(self):
        from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan
        from research.forward_loom_bobbin.spool.forward_loom_bobbin_spool import encode as install, step

        phases = (HIGH, PULSE, (0, 4, 2, 0), (3, 3, 2, 1))
        data = ((0, 1, 2), (1, 4, 0), (1,), (3, 2, 4, 3, 1, 4))
        lanes = []
        expected = ()
        for p, w in zip(phases, data):
            q, y = drive(p, w)
            lanes.append((p, w, q))
            expected += y
        w = parallel(4, lanes)
        self.assertLessEqual(len(w), sum(map(len, data))+len(lanes)*30*2**3)
        self.assertEqual(drive(HIGH, w), (HIGH, expected))
        t, raw = 0, install(w)
        self.assertEqual(len(raw), 30*len(w)+16)
        for _ in range(6):
            t, raw = step(t, raw)
        self.assertEqual(scan(t, raw), (4, expected))
        with self.assertRaisesRegex(ValueError, "histories"):
            parallel(3, lanes)
