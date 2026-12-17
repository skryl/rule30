import unittest

from research.transit.instruction.transit_instruction import ROOT
from research.transit.lag.transit_lag import combine, gate, readout, replay, solve, states, toggle


class LagTest(unittest.TestCase):
    def test_all_three_bit_readouts(self):
        line, _ = toggle(3, 8)
        words = states(3)[:8]
        seen = set()
        for h in range(256):
            mask = readout(3, h)
            self.assertEqual(len(mask), 8)
            seen.add(mask)
            self.assertEqual([combine(line, mask, k) for k in range(8)], [h >> x & 1 for x in words])
        self.assertEqual(len(seen), 256)
        with self.assertRaises(ValueError):
            solve([1, 1], [1, 0])

    def test_mixed_clocks(self):
        n = 7
        for mode in (0, 128, 255, 0b10101010):
            raw = states(n+2, mode)
            line, table = toggle(n, mode)
            self.assertEqual(sum(table) % 2, 1)
            self.assertEqual(sorted(raw[:512]), list(range(512)))
            for t in range(512):
                self.assertEqual((raw[t] ^ raw[t+1]) >> n & 1, table[raw[t] & 127])
            for a in range(n):
                for b in range(a+1, n):
                    context, l, r, z = gate(table, a, b)
                    for k in range(16):
                        u, v = k & 1, k >> 1 & 1
                        word = context | (u << a) | (v << b) | ((k >> 2) << n)
                        t = raw.index(word)
                        for beat in (t, t+512):
                            self.assertEqual(raw[beat], word)
                            result = (raw[beat+1] ^ word) >> n & 1
                            self.assertEqual(result, z ^ ((u ^ l) & (v ^ r)))

    @unittest.skipUnless((ROOT / "orbit_fast").is_file(), "build orbit_fast for this replay")
    def test_replay(self):
        self.assertIn(replay(), ("scalar", "avx2", "avx512"))
