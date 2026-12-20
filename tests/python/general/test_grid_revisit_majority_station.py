import unittest
from itertools import product

from research.general.grid_revisit import grid_revisit_majority_station as s
from research.general.orbits.orbits import EXE


class StationTest(unittest.TestCase):
    def test_one_pin(self):
        for n in (0, 1, 5):
            base = ["0"*n, "0"*(n+1), "0"*(n+1)]
            row = s.install(*base)
            self.assertEqual(row.start, -939-5520*n)
            self.assertEqual(row.start+len(row.data)-1, 117+2106*n)
            self.assertEqual((row.left, row.right), ("0", "0"))
            for i, lane in enumerate(("vote", "D", "E")):
                for j in range(len(base[i])):
                    z = base.copy()
                    z[i] = z[i][:j]+"1"+z[i][j+1:]
                    x = s.install(*z)
                    diff = [x.start+k for k, (a, b) in enumerate(zip(x.data, row.data)) if a != b]
                    self.assertEqual(diff, [s.pin(n, j, lane)])
        with self.assertRaises(ValueError):
            s.install("1", "1", "0")

    def check(self, votes, d, e, backend="auto"):
        row = s.install(votes, d, e)
        n = len(votes)
        engine, actual = s.observe(row, n, backend=backend)
        runner, trial = s.observe(row, n, backend=backend, flip_at=actual.index)
        self.assertEqual(engine, runner)
        i = votes.count("1")
        a, b = int(d[i]), int(e[i])
        self.assertEqual(actual, s.Access(i, 201+4536*n+984*i, a, a | b, a | b))
        self.assertEqual(trial, s.Access(i, actual.tick, a, (1-a) | b, (1-a) | b))

    def test_empty(self):
        self.check("", "0", "1", "python")

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_generated(self):
        for w in product("01", repeat=3):
            self.check("".join(w), "0010", "1101")
            self.check("".join(w), "1101", "0000")


if __name__ == "__main__":
    unittest.main()
