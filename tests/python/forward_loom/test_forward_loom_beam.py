import unittest

from research.forward_loom.beam.forward_loom_beam import install, replay
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import compile_trace, words


class BeamTests(unittest.TestCase):
    def test_all_small(self):
        for bits in words(5):
            if bits:
                z = replay(bits, 2, backend="python")
                self.assertEqual(z.words, (bits,)*3)
                self.assertEqual(z.patch.data, compile_trace(bits).data)
                self.assertEqual(z.patch.start, 1-len(bits)-2*z.spacing)

    def test_preimage(self):
        for spare in ("00110101100101", "0"*31, "1"*31):
            z = replay("0001100", 3, spare=spare, backend="python")
            self.assertEqual(z.words, ("0001100",)*4)
            self.assertEqual(len(z.patch.data), 7+len(spare))

    def test_intervention(self):
        bits = "11101101"
        for i in range(3):
            for k in range(len(bits)):
                z = replay(bits, 3, flip=(i, k), backend="python")
                self.assertEqual(z.words[:i], (bits,)*i)
                self.assertEqual(z.words[i:], (z.words[i],)*(4-i))
                self.assertEqual(z.words[i][:k], bits[:k])
                self.assertNotEqual(z.words[i][k], bits[k])

    def test_multiple_writes(self):
        bits = "100101100"
        w = len(bits)
        d = 1 << w
        x = install(bits)
        flips = [(i, -d) for i in [1, 2, 3, 6, 8]]
        flips.extend((i, -d-1) for i in range(w))
        windows = [(i, -d, 1) for i in range(w)] + [(d+i, 0, 1) for i in range(w)]
        _, hits = sample(x, windows, "python", flips=flips)
        want = [str(int(hits[t]) ^ ((t, -d) in flips)) for t in range(w)]
        self.assertEqual(hits[w:], want)

    @unittest.skipUnless(EXE.is_file(), "needs native replay")
    def test_long(self):
        bits = "11001110100101"
        z = replay(bits, 2, flip=(1, 8))
        self.assertEqual(z.spacing, 16384)
        self.assertEqual(z.words[0], bits)
        self.assertEqual(z.words[1], z.words[2])
        self.assertNotEqual(z.words[1], bits)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            install("")
        with self.assertRaises(ValueError):
            install("X")
        with self.assertRaises(ValueError):
            install("0", passes=0)
        with self.assertRaises(ValueError):
            replay("0", flip=(1, 0))
        with self.assertRaises(ValueError):
            replay("0", flip=(0, 1))


if __name__ == "__main__":
    unittest.main()
