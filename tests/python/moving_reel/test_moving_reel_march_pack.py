import unittest
from itertools import product

from research.moving_reel.march_pack.moving_reel_march_pack import install, output, replay
from research.general.orbits.orbits import sample


class MarchPackTest(unittest.TestCase):
    def test_insertion(self):
        triples = set()
        for x, y, op in product(range(2), range(2), range(4)):
            r = replay(str(op), x, y, delays=[op+2*x], east="11100101001000")
            self.assertEqual(r.triples, (f"{op % 2}{1-y}{1-x}",))
            self.assertEqual(r.history, (f"{x}{y}", "".join(map(str, output(op, x, y)))))
            triples.update(r.triples)
        self.assertEqual(len(triples), 8)

    def test_mixed_program(self):
        r = replay("0123", 1, 1, delays=[1, 2, 0, 3])
        self.assertEqual(r.history, ("11", "10", "11", "10", "01"))
        self.assertEqual((r.last_tick, r.last_origin), (1464, -731))

    def test_repeated_clock(self):
        for x, y in product(range(2), repeat=2):
            r = replay("23", x, y, turns=8)
            self.assertEqual(len(set(r.triples)), 8)
            self.assertEqual(r.history[0], r.history[-1])
            self.assertEqual((r.last_tick, r.last_origin), (2380, -1174))
            row = install("23", x, y, turns=16)
            checks = [(215+582*n, -83-287*n, 1) for n in range(8)]
            _, pulses = sample(row, checks)
            phase = (0 if x else 2)+(x ^ y)
            self.assertEqual(pulses, [str(int(i % 4 == phase)) for i in range(8)])

    def test_backgrounds(self):
        r = replay("2", 1, 1, full=True)
        self.assertEqual(r.history, ("11", "10"))
        a = install("23", 0, 0, turns=1)
        b = install("23", 1, 1, turns=3)
        self.assertEqual([j for j in range(-511, 24) if a[j] != b[j]], [11, 12])

    def test_bad_inputs(self):
        for program, kwargs in [("7", {}), ("", {"turns": 2}), ("3", {"turns": 3, "full": True})]:
            with self.assertRaises(ValueError):
                install(program, 0, 1, **kwargs)
