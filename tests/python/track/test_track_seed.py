from itertools import product
import unittest

from research.track.seed import track_seed as seed


class SeedTests(unittest.TestCase):
    def test_raw_input(self):
        with self.assertRaises(ValueError):
            seed.install("")
        for n in range(1, 7):
            for bits in product("01", repeat=n):
                row = seed.install("".join(bits))
                self.assertEqual(row.start, -n-2)
                self.assertEqual(len(row.data), 2*n+5)
                self.assertEqual(row.data[:2], "10")
                self.assertEqual(row.data[-1], "1")
                self.assertEqual("".join(str(row[-i]) for i in range(n)), "".join(bits))

    def test_separate_orbits(self):
        found = set()
        for n in range(1, 4):
            for bits in product("01", repeat=n):
                row = seed.install("".join(bits))
                for raw in row.cone(-30, 30, 20):
                    s = "".join(map(str, raw)).strip("0")
                    self.assertNotIn(s, found)
                    found.add(s)

    def test_startup(self):
        for n in range(1, 4):
            for bits in product("01", repeat=n):
                word = "".join(bits)
                boot = seed.Start(seed.install(word), n)
                when = seed.body(word)+1
                opening = []
                for i in range(when+n+2):
                    packet = boot.tick(seed.Packet(False, False))
                    if packet is not None:
                        opening.append(i)
                self.assertEqual(opening, [when+n-1, when+n, when+n+1])

    def test_singletons(self):
        for word, rules, t in (("0", ("1",), 23), ("1", ("",), 23),
                               ("1", ("0",), 137)):
            self.assertIsNone(seed.replay(word, rules, t-1, "python").stop)
            self.assertEqual(seed.replay(word, rules, t, "python", width=2).stop, t)

    def test_literal(self):
        for word in ("0", "1", "00", "01", "10", "11"):
            for rules in product(("", "0", "1"), repeat=2):
                a = seed.replay(word, rules, 410, "python", width=3)
                b = seed.replay(word, rules, 410, "python", literal=True)
                self.assertEqual(a, b)
                self.assertEqual(a.heads[0][2], int(word[0]))

    @unittest.skipUnless(seed.EXE.is_file(), "make orbit_fast")
    def test_generated(self):
        for word in ("01", "11"):
            a = seed.replay(word, ("0", "10"), 66000)
            b = seed.replay(word, ("0", "10"), 66000, "scalar")
            self.assertEqual(a[1:], b[1:])
            if word == "01":
                self.assertEqual(a.opening, 112)
                self.assertEqual(a.heads[2], (5128, -4, 1))
                self.assertEqual(a.completions[-1], (65547, -7))
                self.assertEqual(a.stop, 65554)
            else:
                self.assertEqual(a.opening, 116)
                self.assertEqual(a.heads[2], (39688, -4, 0))
                self.assertIsNone(a.stop)


if __name__ == "__main__":
    unittest.main()
