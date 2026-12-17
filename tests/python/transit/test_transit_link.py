import unittest
from itertools import product

from research.transit.instruction.transit_instruction import ROOT
from research.transit.link.transit_link import orbit


class LinkTest(unittest.TestCase):
    def test_pulses_and_feedback(self):
        phases = set()
        delays = set()
        for seed in (1, 9, 15, 23, 39, 367):
            o = orbit(seed, 12)
            for i in range(13):
                if o.rays[i] >= seed.bit_length()+1:
                    g = o.gate(i)
                    phases.add(g.signs)
                    delays.add(g.delay)
                    o.verify(i, 8)
        self.assertEqual(len(phases), 8)
        self.assertTrue({1, 2, 3} <= delays)

    def test_all_short_scripts(self):
        o = orbit(1, 9)
        for width in range(8):
            for d, *word in product(range(2), repeat=width+1):
                times = o.schedule(1, d, word)
                self.assertEqual(o.bit(times[-1], 1+width), (d + sum(word)) % 2)
                self.assertEqual(o.bit(times[0], 1), d)

    def test_lossless_branches(self):
        o = orbit(15, 12)
        for i in range(4, 9):
            g = o.gate(i)
            for d in (0, 1):
                m = {}
                for q in range(d, 128, 2):
                    old = o.read(g.period*q, i+1, 6)
                    new = o.read(2*g.period*g.route(q), i+1, 6)
                    self.assertEqual(new & 1, old & 1 ^ d)
                    m[old] = new
                self.assertEqual(sorted(m.values()), list(range(64)))
                for a in range(64):
                    for j in range(6):
                        self.assertEqual((m[a] ^ m[a ^ 1 << j]) % (2 << j), 1 << j)

    def test_fixed_schedule(self):
        o = orbit(1, 12)
        for i in range(1, 12):
            for q in range(32):
                k = o.gate(i).route(q)
                if k != q:
                    self.assertLess(abs(k-4), abs(q-4))
        with self.assertRaises(ValueError):
            o.gate(0)

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_native(self):
        for seed in (1, 15, 367):
            o = orbit(seed, 12)
            times = set()
            for i in range(1, 13):
                if o.rays[i] < seed.bit_length()+1:
                    continue
                times.update(o.verify(i, 8))
                if i < 12:
                    word = [j & 1 for j in range(i, 12)]
                    chain = o.schedule(i, 1, word)
                    times.update(chain)
                    times.update(t + o.gate(j).delay for j, t in enumerate(chain[:-1], i))
            o.replay(times)


if __name__ == "__main__":
    unittest.main()
