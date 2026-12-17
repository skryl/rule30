import itertools
import random
import unittest

from research.general.four.four import DATES, advance, bit, encode, phase, ray, replay, write


def expected(n, x):
    return tuple(format((x-j) % (1 << n), f"0{n}b") for j in range(5))


def at_108(word, a, w):
    row, j = encode(word)
    row = write(advance(row, 1), j + 24, 1-a)
    return write(advance(row, 107), j - 125, w), j


class FourTests(unittest.TestCase):
    def test_all_small(self):
        for n in range(2, 8):
            for x in range(1 << n):
                trace = replay(format(x, f"0{n}b"))
                self.assertEqual(trace.low_cycle, expected(2, x))
                self.assertEqual(trace.words, expected(n, x))

    def test_long(self):
        rng = random.Random(500)
        for n in (13, 26, 53):
            x = rng.getrandbits(n)
            self.assertEqual(replay(format(x, f"0{n}b")).words, expected(n, x))

    def test_single_site_input(self):
        row, j = encode("0"*12)
        for i in range(12):
            other, k = encode(format(1 << i, "012b"))
            self.assertEqual(k, j)
            self.assertEqual(row ^ other, 1 << (j + ray(i)))

    def test_low_choice(self):
        for v, b in itertools.product(range(2), repeat=2):
            word = "11100" + str(v) + str(b)
            self.assertEqual(replay(word, low=b), replay(word[:-1]+str(1-b)))

    def test_delayed_choice(self):
        for v, w in itertools.product(range(2), repeat=2):
            a, j = at_108("011100" + str(v) + "1", 1, w)
            b, k = encode("011100" + str(w) + "1")
            self.assertEqual(k, j)
            self.assertEqual(a, advance(b, 108))

    def test_early_choice(self):
        a = replay("101010", second=0)
        b = replay("101010", second=1)
        self.assertNotEqual(a.words[0], b.words[0])
        self.assertEqual([s[:-2] for s in a.words], [s[:-2] for s in b.words])

    def test_mux_and_nand(self):
        for v, a, w in itertools.product(range(2), repeat=3):
            z = replay("00000"+str(v)+"0", low=1-a, second=w)
            self.assertEqual(z.words[2][:-2], str(1-(w if a else v))*5)
            self.assertEqual(z.words[3][:-2], str(1-(a & w))*5)

    def test_every_high_write(self):
        for a, w in itertools.product(range(2), repeat=2):
            row, j = at_108("0010110", a, w)
            for i in range(2, 7):
                other, _ = at_108(format(0b0010110 ^ (1 << i), "07b"), a, w)
                t = DATES[0] + phase(i) - 108
                self.assertEqual(advance(row, t) ^ advance(other, t), 1 << (j+ray(i)))

    def test_three_writes(self):
        for a, w, b in itertools.product(range(2), repeat=3):
            for i in range(2, 6):
                answer = replay("00000001", low=1-a, second=w, high=(i, b)).words[3]
                self.assertEqual(int(answer[-1-i]), b ^ (1 - (a & w)))
                self.assertEqual(answer[:-1-i], str((1 - (a & w)) & (1-b)) * (7-i))

    def test_fresh_digits(self):
        for a, w in itertools.product(range(2), repeat=2):
            row, j = at_108("0010110", a, w)
            for i in range(2, 7):
                t = DATES[0] + phase(i) - 108
                self.assertNotEqual(bit(advance(row, t-1), j+ray(i)),
                                    bit(advance(row, t), j+ray(i)))

    def test_invalid(self):
        for word in ("", "0", "2", "100a"):
            with self.assertRaises(ValueError):
                replay(word)
        with self.assertRaises(ValueError):
            replay("110", high=(0, 1))
