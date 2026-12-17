import itertools
import unittest
from unittest.mock import patch

from research.general.orbits.orbits import sample
from research.two_ray.overview.two_ray import State, advance, distances, sync
from research.two_ray.overview.two_ray_columns import Reader, bit, column, distance, phase, word
from research.two_ray.overview.two_ray_stored import decode, encode, install, observe, program, replay


class Stored(unittest.TestCase):
    def test_columns(self):
        # Independently evolve every intermediate row, including non-ray sites.
        r, mask = 1, (1 << 38)-1
        for t in range(8193):
            for d in range(38):
                self.assertEqual(bit(t, d), (r >> d) & 1)
            r = advance(r, 1, mask)
        self.assertEqual(tuple(map(distance, range(17))), distances(17))
        for i in range(18):
            self.assertEqual(column(distance(i))[0], 2 << i)

    def test_rom(self):
        for n in range(1, 6):
            ops = [("halt",)]
            for axis in ("X", "Y"):
                ops.extend(("inc"+axis, q) for q in range(n))
                ops.extend(("dec"+axis, q, r) for q in range(n) for r in range(n))
            for i in range(len(ops)):
                table = tuple(ops[(i+k) % len(ops)] for k in range(n))
                bits = program(table)
                self.assertEqual(len(bits), n*(2*n+2))
                self.assertEqual(decode(bits), table)
                with self.assertRaises(ValueError):
                    decode(bits[:-1])

    def test_finite_input(self):
        for op, x, y in [(("halt",), 0, 0), (("incX", 0), 1, 1), (("decY", 0, 0), 1, 0)]:
            w = encode((op,), State(0, x, y))
            a = phase(w)
            self.assertEqual(a, sync(0, w))
            row = install(w)
            self.assertEqual(row.start, 14-2*a)
            probes = [(t, 14+t-distance(len(w)-1), distance(len(w)-1)+1)
                      for t in (0, 1, 14, 64)]
            _, rows = sample(row, probes, "python")
            for (t, _, _), data in zip(probes, rows, strict=True):
                self.assertEqual(tuple(int(data[-1-distance(i)]) for i in range(len(w))),
                                 word(a+t, len(w)))

    def test_self_delimiting(self):
        for axis, dates in [("X", [4621791, 8596963045, 17187837245]),
                            ("Y", [2970903, 8595548391, 17191771687])]:
            table = (("dec"+axis, 0, 1), ("halt",))
            reader = Reader()
            path = list(replay(table, State(0, 1, 1), 3, reader))
            self.assertEqual([t for t, _, _ in path], dates)
            self.assertEqual([z for _, _, z in path], [0, 1, None])
            self.assertEqual(reader.reads, 361)
            with self.assertRaises(ValueError):
                reader(0, 1)
            # No source step or encoder is called by the observer.
            with patch.object(State, "step", side_effect=AssertionError), \
                    patch("research.two_ray.overview.two_ray_stored.encode", side_effect=AssertionError):
                raw = list(observe(dates[0], Reader()))
            self.assertEqual([q for _, p, q, _ in raw if p == table], [0, 0, 1])

    def test_growth_and_absorbing_zero(self):
        for axis, op in itertools.product(("X", "Y"), ("inc", "dec")):
            table = ((op+axis, 0) if op == "inc" else (op+axis, 0, 0),)
            path = list(replay(table, State(0, 0, 0), 4))
            self.assertEqual(path[-1][1].x+path[-1][1].y, 4 if op == "inc" else 0)
            for (t, _, _), (u, s, _) in zip(path, path[1:]):
                record = encode(table, s)
                n = len(record)
                self.assertEqual(u, phase(record, t+1)+(16 << n)*(1+distance(n+2)))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            next(observe(0, Reader()))
        with self.assertRaises(ValueError):
            encode((("incX", 1),), State(0, 0, 0))
        with self.assertRaises(ValueError):
            list(replay((("halt",),), State(0, 0, 0), -1))
