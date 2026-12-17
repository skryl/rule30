import itertools
from unittest import TestCase
from unittest.mock import patch

from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State, advance
from research.two_six.log.two_six_log import (LimitError, Stream, audit, bits, encode, install, observe,
                         parse, replay, support, symbols)
from research.two_six.overview.two_six import initial, step


class SixLogTest(TestCase):
    def test_lean_inputs(self):
        # Full outputs of Ray.Field.encoder.data (Log.input p c).
        c = State(0, 0, 0)
        inc = (("incX", 0),)
        self.assertEqual(encode(inc, initial(inc, c)), (1, 0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1))
        self.assertEqual(install(inc, c), Row("1011011101000101010011111011001000111", -22))
        self.assertEqual(install((("halt",),), c),
                         Row("1011110111000110100011000111000101111", -22))

    def test_stored_table_and_old_digits_remain(self):
        c = State(0, 0, 0)
        for op, date in (("incX", 3056640), ("incY", 658432), ("decX", 3226624),
                         ("decY", 3007488), ("halt", 922624)):
            p = ((op, 0),) if op.startswith("inc") else ((op, 0, 0),)
            if op == "halt":
                p = (("halt",),)
            s = Stream(install(p, c))
            with patch.object(State, "step", side_effect=AssertionError), \
                    patch("research.two_six.log.two_six_log.step", side_effect=AssertionError):
                t = s.dispatch(0)
            self.assertEqual(t, date)
            self.assertEqual(s.header(t), (p, 4))
            ds = s.payload(t, 4)
            r = initial(p, c)
            self.assertEqual(parse(ds, 1), [r, step(p, r)])
            self.assertEqual(audit(p, ds), (r, step(p, r)))
            self.assertEqual(s.orbit.word(t, 10), s.orbit.word(0, 10))

    def test_every_three_bit_append_is_earliest(self):
        p = (("incY", 0),)
        row = install(p, State(0, 0, 0), stored=False)
        s = Stream(row, p)
        mask = (1 << 96)-1
        x = int(row.data, 2)
        rays = []
        for i in range(18):
            diff = x ^ advance(x, 1 << i, mask)
            rays.append((diff & -diff).bit_length()-1)
            self.assertEqual(rays[-1], s.orbit.distance(i))
        t = 0
        for i, d in ((6, 6), (9, 3), (12, 0)):
            u = s.append(t, i, d)
            self.assertGreater(u, t)
            self.assertEqual((u-t) % (1 << i), 0)
            self.assertLess(u-t, 64 << i)
            desired = bits((d, 7))
            previous = x & ((1 << rays[i])-1)
            for v in range(t, u, 1 << i):
                self.assertNotEqual(tuple((x >> r) & 1 for r in rays[i:i+6]), desired)
                x = advance(x, 1 << i, mask)
            self.assertEqual(x & ((1 << rays[i])-1), previous)
            self.assertEqual(tuple((x >> r) & 1 for r in rays[i:i+6]), desired)
            t = u
        self.assertEqual((t, s.dispatch(0)), (37824, 37824))

    def test_physical_decrements_and_zero_branches(self):
        for axis, c, u in (("X", State(0, 1, 0), 7885312), ("Y", State(0, 0, 1), 6137344)):
            p = (("dec"+axis, 0, 1), ("halt",))
            visits = list(replay(p, c, 1, stored=False))
            self.assertEqual(visits[-1], (u, State(0, 0, 0), (0, (1, 0, 0)), 24))
            visits = list(replay(p, State(0, 0, 0), 1, stored=False))
            self.assertEqual(visits[-1], (912832, State(1, 0, 0), (1, (1, 0)), 21))

    def test_certificate_checks_every_neighbor(self):
        p = (("decX", 0, 1), ("incY", 2), ("halt",))
        for x, y in itertools.product(range(5), repeat=2):
            z = initial(p, State(0, x, y))
            ds = symbols(z)
            b = z
            for _ in range(x+2):
                b = step(p, b)
                ds += symbols(b)
            self.assertEqual(audit(p, ds), (z, b))
            for j in range(len(symbols(z)), len(ds)):
                if ds[j] < 6:
                    forged = ds[:j]+((ds[j]+1) % 6,)+ds[j+1:]
                    self.assertIsNone(audit(p, forged))
        for bad in ((), (6,), (0,), (7,), (6, 6, 1), (6, 1, 6)):
            self.assertIsNone(audit((("halt",),), bad))

    def test_input_independent_one_row_check(self):
        c = State(0, 0, 0)
        for p, decision in (((("halt",),), True), ((("incX", 0),), False)):
            row = install(p, c)
            # A full period of all thirteen initial rays, with no date supplied.
            for t in (0, 8192):
                v = support(row, t, "python")
                self.assertEqual(len(v), len(row.data)+2*t)
                self.assertEqual(observe(v), decision)
                # The western spare bit is outside all the log rays. A forged
                # root passes the record checks and fails physical validation.
                changed = v[:-2]+str(1-int(v[-2]))+v[-1:]
                actual = Stream(Row(changed[::-1], 15-len(changed)))
                self.assertEqual(actual.payload(0, 4), (6, 1))
                self.assertFalse(observe(changed))
        for bad in ("", "0", "101", "1001", "111111"):
            self.assertFalse(observe(bad))

    def test_replay_limits(self):
        p = (("incX", 0),)
        with self.assertRaises(LimitError):
            list(replay(p, State(0, 0, 0), 2))
        with self.assertRaises(LimitError):
            install(p, State(0, 3, 3))
        with self.assertRaises(ValueError):
            support(install(p, State(0, 0, 0)), -1)
