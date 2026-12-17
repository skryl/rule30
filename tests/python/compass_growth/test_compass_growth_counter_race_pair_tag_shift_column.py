import itertools
import unittest

from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import PROGRAM, block, encode, tape
from research.compass_growth.counter_race_pair_tag_shift_column.compass_growth_counter_race_pair_tag_shift_column import (
    EMPTY, IDLE, Token, install, observe, receive, replay,
)
from research.general.orbits.orbits import first, sample


class TestShiftColumn(unittest.TestCase):
    def test_install(self):
        for marker in (None, 0, 1):
            w = tape(1, marker)
            z = install(w)
            prior = encode(w)
            self.assertEqual((z.left, z.right), (prior.left, prior.right))
            _, (out,) = sample(z, [(4, prior.start, len(prior.data))])
            self.assertEqual(out, prior.data)

    def test_stationary_alarm(self):
        for n in range(4):
            w = tape(n)
            b = block(n)
            v = replay(n)
            self.assertEqual(v.alarm, 44*b+10)
            self.assertEqual(len(v.consumed), 8*b)
            self.assertEqual(v.tokens[:10], (IDLE,)*10)
            self.assertEqual(v.tokens[10:12], (Token(1, "1"), Token(2, "0")))
            self.assertEqual(v.tokens[-1], EMPTY)
            self.assertEqual(first(install(w), "1111", v.alarm+50, site=8, vertical=True)[1], v.alarm)
            for i, (_, state) in enumerate(PROGRAM.states(w, 8*b)):
                report = 10+11*(i//2)+i % 2
                self.assertEqual(v.tokens[report], Token(i % 2+1, state[0]) if state else EMPTY)

    def test_three_bit_lower_bound(self):
        for n in range(3):
            for k in range(n+1):
                v = replay(n, k, laps=50)
                self.assertIsNone(v.alarm)
                self.assertNotIn("1111", v.stream)
                t = 22*block(k)+6
                seen = {v.stream[j:j+3] for j in range(t-9, t)}
                self.assertEqual(seen, set(map("".join, itertools.product("01", repeat=3))))

    def test_both_switches(self):
        for n, k in ((0, 0), (2, 0), (2, 2)):
            a = replay(n)
            b = replay(n, k)
            u = replay(n, insert=block(k))
            v = replay(n, k, remove=True)
            t = 22*block(k)+6
            self.assertEqual(u.stream, a.stream[:t]+b.stream[t:])
            self.assertEqual(v.stream, b.stream[:t]+a.stream[t:])
            self.assertEqual(u.edits, ((t, 11),))
            self.assertEqual(v.edits, u.edits)
            self.assertIsNone(u.alarm)
            self.assertEqual(v.alarm, a.alarm)
            self.assertEqual(u.tokens, a.tokens[:t+6]+b.tokens[t+6:])
            self.assertEqual(v.tokens, b.tokens[:t+6]+a.tokens[t+6:])
            if k == n:
                self.assertEqual(v.removed, (4, 1))

    def test_admissions(self):
        for j in (0, 1, 10, 11, 21):
            v = replay(0, insert=j, laps=35)
            self.assertIsNone(v.alarm)
            self.assertEqual(v.consumed[4*j+2], (22*j+15, "0", (-2, 0)))
        for i in (0, 1, 23, 43):
            v = replay(0, admit=i, laps=35)
            self.assertEqual(v.consumed[2*i+1], (11*i+5, "1", (-2, 0)))
            self.assertIsNone(v.alarm)
        self.assertEqual(v.consumed[88], (488, "0", (466, 1)))

    def test_stream_only(self):
        v = replay(0, 0)
        self.assertEqual(tuple(observe(v.stream)), v.tokens)
        self.assertEqual(receive("1111"), EMPTY)
        self.assertEqual(receive("10100101111"), EMPTY)
        for register in ("2", "0"*12):
            with self.assertRaises(ValueError):
                receive(register)
        for opts in ({"remove": True}, {"insert": 22}, {"admit": 44}, {"admit": 0, "insert": 0}):
            with self.assertRaises(ValueError):
                replay(0, **opts)

    def test_backend_agreement(self):
        for opts in ({"marker": 0, "remove": True}, {"admit": 0}):
            self.assertEqual(replay(0, **opts), replay(0, backend="python", **opts))


if __name__ == "__main__":
    unittest.main()
