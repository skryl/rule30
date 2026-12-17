from itertools import product
import unittest

from research.general.orbits.orbits import EXE, sample
from research.general.ray_listen.ray_listen import Readout, carry, crossing, decode, delta, pairs, rotate
from research.general.rule30.rule30 import Row


class ListenTest(unittest.TestCase):
    def test_small_words(self):
        # Include seeds whose retained register starts to the right of 0.
        for seed in ("1", "10011", "010101100011", "00000000000100"):
            for width in range(2, 7):
                b = Readout(seed, width)
                words = {b.word(t) for t in range(b.period)}
                self.assertEqual(len(words), b.period)
                for i in range(b.period):
                    self.assertEqual(b.encode(b.word(i)), i)
                    y = int(b.actions[i:] + b.actions[:i], 2)
                    self.assertGreater(y, 0)
                self.assertEqual(len({b.actions[i:]+b.actions[:i] for i in range(b.period)}),
                                 b.period)

    def test_common_preparation(self):
        b = Readout("1011", 5)
        for a in product("01", repeat=b.width):
            word = "".join(a)
            _, i, raw = b.read(word, receiver="011101")
            self.assertEqual(b.recover(raw), (i, word))
            _, k, other = b.read(word, receiver="000000")
            self.assertEqual(i, k)
            self.assertNotEqual(raw[0], other[0])
            self.assertEqual(delta(raw), delta(other))
            self.assertEqual(decode(raw), decode(other))

    def test_read(self):
        b = Readout("1", 5)
        self.assertEqual(b.rays, (-1, -3, -4, -6, -7))
        _, index, z = b.read("10110", backend="python")
        self.assertEqual(index, 21)
        self.assertEqual(z, "010101010101111010001011001010100")

    def test_untouched(self):
        for seed, width, t in (("1", 4, 323), ("100011", 6, 18), ("1", 10, 2057)):
            b = Readout(seed, width)
            _, events = b.visits(t)
            self.assertEqual(len(events), b.period//2)
            self.assertEqual({(bits[0], (v-u-1) % 2) for u, bits, _, _, v, _ in events},
                             set(product("01", (0, 1))))

    def test_consecutive_visits(self):
        b = Readout("1", 5)
        _, events = b.visits(diagnostic=True)
        self.assertIn((3, "11", 0, 1, 6, 1), events)
        self.assertIn((15, "11", 0, 1, 20, 0), events)
        _, trace = sample(Row("1"), [(t, t+b.j-2, 5) for t in range(36)])
        self.assertIn((7, "10", "01", "11", 1, 1, "00"), list(pairs(trace)))
        self.assertEqual(rotate(rotate("10", "01"), "11"), "00")

    def test_on_arbitrary_data(self):
        for word in ("1010101", "101101010111101", "100000000100100"):
            _, trace = sample(Row(word, -6), [(i, i-6, 5) for i in range(201)])
            for _, v, a, b, _, _, out in pairs(trace):
                self.assertEqual(out, rotate(rotate(v, a), b))
                self.assertNotEqual((a, b), ("10", "10"))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for the long replay")
    def test_crossing(self):
        _, cases, width = crossing()
        self.assertEqual(cases, 1920)
        self.assertEqual(width, 3646)

    def test_bad_inputs(self):
        for seed, n in (("0", 3), ("", 4), ("1", 1), ("0x1", 5)):
            with self.assertRaises(ValueError):
                carry(seed, n)
        for film in ("", "1", "101", "01010", "00000", "x"):
            with self.assertRaises(ValueError):
                decode(film)
        b = Readout("1", 3)
        with self.assertRaises(ValueError):
            b.recover("0"*9)
        with self.assertRaises(ValueError):
            b.recover("111")
        with self.assertRaises(ValueError):
            b.encode("1")
        with self.assertRaises(ValueError):
            b.visits(-1)


if __name__ == "__main__":
    unittest.main()
