"""Period-doubling arithmetic, open-tail certificates and raw AVX replays."""

from itertools import product
import unittest

from research.general.lamp_stop import (
    octave_half as half,
    octave_half_gate as gate,
    octave_half_replay as live,
    octave_half_triad as triad,
)


class Half(unittest.TestCase):
    def test_certificates(self):
        for mod in (half, gate, triad):
            self.assertEqual(mod.lean(), mod.CHECK.read_text())
        self.assertEqual([n for n, _ in half.profile()], [14, 62])
        self.assertEqual(len(list(gate.results())), 8)

    def test_first_departure(self):
        seen = set()
        for k, _, _, _, lag, size, z, _, contact, _ in triad.profiles():
            d, e, f = (k >> i & 1 for i in range(3))
            t = 146+68*(k//2)+(9+d if e else 4)+lag
            self.assertEqual(t, [158, 158, 232, 232, 292, 292, 363, 367][k])
            self.assertEqual(size, [9, 13, 4, 4, 11, 15, 8, 6][k])
            self.assertEqual(z, [138, 446, 10, 8, 439, 9719, 107, 36][k])
            self.assertEqual(tuple((contact >> i) & 1 for i in (6, 9, 0, 7, 10)),
                             (d, e, f, 1-(d & e), d ^ e))
            seen.add((t % 272, z % 128))
        self.assertEqual(len(seen), 8)

    def test_clock_padding(self):
        for weights in ((0,), (1, 2, 4), (1, 0, 837, 9), (3, 3, 3, 2)):
            pad = None
            for bits in product((False, True), repeat=len(weights)):
                v = list(zip(weights, bits, strict=True))
                code = live.encode(v)
                if pad is None:
                    pad = code[len(v):]
                self.assertEqual(code[len(v):], pad)
                self.assertEqual(live.pace.padding(code), 0)
                self.assertEqual(live.pace.age(code) % 4, 0)
                self.assertEqual(live.pace.delay(code), sum(w for w, b in v if not b))
        with self.assertRaises(ValueError):
            live.encode([])

    @unittest.skipUnless(live.EXE.is_file(), "build orbit_fast")
    def test_weighted_row(self):
        for i in range(8):
            v = live.pace.dense(f"{i:03b}"[::-1])
            r = live.replay(v)
            self.assertEqual(r.digits, tuple((i >> j) & 1 for j in range(3)))
            self.assertEqual(r.onsets[-1], 265744+[158, 158, 232, 232, 292, 292, 363, 367][i])
            self.assertEqual(r.nand, int(i != 7))
            self.assertEqual(r.majority, int(sum(r.digits) >= 2))

    @unittest.skipUnless(live.EXE.is_file(), "build orbit_fast")
    def test_carry(self):
        v = live.pace.dense("110")
        raw, changed = (live.replay(v, flip=f) for f in (None, "carry"))
        self.assertEqual(raw.onsets, (265958, 265968, 265976))
        self.assertEqual(raw.digits, changed.digits)
        self.assertEqual((raw.majority, changed.majority), (1, 0))


if __name__ == "__main__":
    unittest.main()
