import unittest
from itertools import product

from research.moving_reel.march_pivot.moving_reel_march_pivot import install, replay
from research.general.orbits.orbits import sample


class MarchPivotTest(unittest.TestCase):
    def test_eight_records_and_veto(self):
        triples = set()
        for b, x, y in product(range(2), repeat=3):
            args = (str(b), x, y)
            kwargs = {"delays": [2*x+y], "east": "11100101001000"}
            r = replay(*args, **kwargs)
            self.assertEqual(r.headers, str(1 ^ b ^ (x & (1-y))))
            self.assertEqual(r.history[-1], f"{y if b else x}{int(x == y)}")
            q = replay(*args, veto=0, **kwargs)
            self.assertEqual(q.triples, r.triples)
            self.assertEqual(q.headers, r.headers)
            self.assertNotEqual(q.history[-1], r.history[-1])
            triples.update(r.triples)
        self.assertEqual(len(triples), 8)

    def test_mixed_program(self):
        args = ("0101", 1, 0)
        delays = [1, 2, 3, 0]
        r = replay(*args, delays=delays)
        self.assertEqual((r.last_tick, r.last_origin), (1848, -858))
        for i in range(4):
            q = replay(*args, delays=delays, veto=i)
            self.assertEqual(q.history[:i+1], r.history[:i+1])
            for u, v in zip(q.history[i+1:], r.history[i+1:]):
                self.assertNotEqual(u, v)

    def test_repetition(self):
        for x, pulses in [(0, "001001"), (1, "000000")]:
            r = replay("1", x, x, turns=6)
            self.assertEqual(r.headers, pulses)
            self.assertEqual(r.history[-1], r.history[0])
            row = install("1", x, x, turns=7)
            checks = [(293+371*n, -131-169*n, 1) for n in range(6)]
            self.assertEqual(sample(row, checks)[1], list(pulses))

    def test_backgrounds(self):
        r = replay("0", 1, 1, full=True)
        self.assertEqual(r.history, ("11", "11"))
        a = install("1", 0, 0, turns=1)
        b = install("1", 1, 1, turns=3)
        self.assertEqual([j for j in range(-574, 24) if a[j] != b[j]], [11, 12])

    def test_bad_inputs(self):
        for program, kwargs in [("2", {}), ("", {"turns": 2}), ("1", {"turns": 3, "full": True}),
                                ("1", {"veto": 1})]:
            with self.assertRaises(ValueError):
                replay(program, 0, 1, **kwargs)
