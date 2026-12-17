import unittest
from itertools import product

from research.general.orbits.orbits import sample as full_cone
from research.penta_toll_swift.wake_adder.penta_toll_swift_wake_adder import (
    Sample, echo, origin, packed, replay, sample, seed, signal,
)


class WakeAdderTests(unittest.TestCase):
    def test_literal_seed(self):
        for b, c, d in product(range(2), range(2), (168, 648, 1128)):
            x = seed(b, c, d)
            literals = {d+3: 1, d+5: b, d+12: c, d+17: 0, d+19: 1}
            for i in range(-90, d+150):
                self.assertEqual(x[i], literals.get(i, int(i % 8 < 3)))

    def test_all_branches(self):
        for n, b, c in product((0, 1, 10, 37), range(2), range(2)):
            r = replay(n, b, c)
            self.assertEqual(r.first, 763+40*n+b+c)
            self.assertEqual(r.pair, (b ^ c, b & c))
            self.assertEqual(r.gates[0][2], (b, 0, 1-c))
            self.assertEqual(r.gates[0][3], 1-(b ^ c))
            self.assertEqual(r.gates[1][3], b ^ c)
            self.assertEqual(r.gates[2][2], (1, b ^ c, 1-c))
            self.assertEqual(r.gates[2][3], b & c)
            self.assertEqual(r.markers[1].left, 1-(b ^ c))

    def test_arbitrary_changes(self):
        for b, c, s, g in product(range(2), range(2), (None, 611, 653, 750, 759), range(2)):
            r = replay(0, b, c, stored=s, reverse_sum=g)
            self.assertEqual(r.pair, ((b ^ g) ^ (c ^ int(s is not None)),
                                      (b ^ g) & (c ^ int(s is not None))))
            self.assertEqual(r.first, 763+(b ^ g)+(c ^ int(s is not None)))
            if s == 750 and not g:
                self.assertEqual(r.changes, ((750, 12),))
            if g:
                self.assertEqual(r.changes[-1], (761, 1))

    def test_reference_detector(self):
        for b, c, s, g in product(range(2), range(2), (None, 611, 750), range(2)):
            r = replay(0, b, c, stored=s, reverse_sum=g)
            y = seed(b, c, 648)
            raw = full_cone(y, [(t, -35, 39) for t in range(766)], "python", flips=r.changes)[1]
            marked = []
            first = []
            for t, row in enumerate(raw):
                # The independent sampler records the cell before any diagnostic on that tick.
                if (t, 1) in r.changes:
                    row = row[:36]+str(1-int(row[36]))+row[37:]
                v = Sample(row[:7], int(row[33]), int(row[36]), int(row[37]))
                if v.marker in ("1101110", "1001001", "1111111"):
                    marked.append(t)
                if signal(v):
                    first.append(t)
            self.assertEqual(marked, [763, 764, 765])
            self.assertEqual(first[0], r.first)

    def test_repeated_half_addition(self):
        for b, c in product(range(2), repeat=2):
            rows = packed(b, c, 648, 7200)
            for t in range(620, 7190, 20):
                bit = lambda a, j: (rows[a] >> j) & 1
                self.assertEqual((bit(t-10, 91), bit(t-10, 114)), (b, c))
                self.assertEqual((bit(t, 112), bit(t, 113), bit(t, 114)), (b, 0, 1-c))
                self.assertEqual(bit(t+1, 114), 1-(b ^ c))
                self.assertEqual((bit(t+3, 116), bit(t+3, 117)), (b ^ c, b & c))
            for t in range(610, 7181):
                self.assertEqual((rows[t] ^ rows[t+20]) & ((1 << 118)-1), 0)
                self.assertEqual((rows[t] ^ rows[t+10]) & ((1 << 114)-1), 0)
                self.assertEqual(((rows[t] ^ rows[t+10]) >> 114) & 1, 1)

    def test_independent_echo(self):
        for b, c, s, k in product(range(2), repeat=4):
            flips = [(643, j) for j, flag in ((-359, s), (-358, k)) if flag]
            req = [(643, -359, 2), (993, -9, 10)]
            sent, received = full_cone(seed(b, c, 168), req, "python", flips=flips)[1]
            self.assertEqual(sent, f"{b ^ c}{b & c}")
            pair = (int(received[9] != received[1]), int(received[8] != received[0]))
            self.assertEqual(pair, echo(b, c, s, k))
            self.assertEqual(pair, ((b & c) ^ k, (b ^ c) ^ s))

    def test_timing_scope(self):
        # A later pulse does not identify the first one. At the third marker every run reports.
        for b, c in product(range(2), repeat=2):
            rows = packed(b, c, 648, 765)
            self.assertTrue(signal(sample(rows, 648, 765)))
            self.assertFalse(signal(sample(rows, 648, 762)))

    def test_invalid(self):
        for bad in (lambda: origin(-1), lambda: seed(1, 1, 9), lambda: seed(2, 0, 648),
                    lambda: replay(0, 1, 1, stored=610), lambda: replay(0, 1, 0, stored=760),
                    lambda: packed(1, 1, 648, 100, [(42, 1)])):
            with self.assertRaises(ValueError):
                bad()


if __name__ == "__main__":
    unittest.main()
