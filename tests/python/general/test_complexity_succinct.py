from itertools import product
from unittest import TestCase, skipUnless

from research.general.complexity import succinct as s
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import words


class SuccinctTest(TestCase):
    def test_codec(self):
        self.assertEqual(s.encode(s.Lit("")), "00100")
        self.assertEqual(s.encode(s.Lit("10")), "001100110")
        self.assertEqual(s.encode(s.Copies(0, s.Lit("1"))), "10100001011")
        for u, v, n in product(words(2), words(2), (0, 1, 2, 7)):
            w = s.Join(s.Lit(u), s.Copies(n, s.Join(s.Lit(v), s.Lit(u))))
            self.assertEqual(s.decode(s.encode(w)), w)
            self.assertEqual(w.width, len(u) + n*(len(v) + len(u)))
            self.assertEqual(s.prefix(w, w.width+2), u + n*(v+u) + "00")

    def test_bad_codes(self):
        code = s.encode(s.Join(s.Lit("011"), s.Copies(18, s.Lit(""))))
        for x in [code[:i] for i in range(len(code))] + [
            code + "0", "11", "000", "00110101", "0011000", "00a", "00101"
        ]:
            with self.subTest(x=x), self.assertRaises(ValueError):
                s.decode(x)
        with self.assertRaises(ValueError):
            s.Copies(-1, s.Lit(""))
        with self.assertRaises(ValueError):
            s.bit(s.Lit("0"), -1)

    def test_deep(self):
        code = "1011001"*2048 + s.encode(s.Lit("100"))
        word = s.decode(code)
        self.assertEqual(s.encode(word), code)
        self.assertEqual(word.width, 3 << 2048)
        self.assertEqual(s.bit(word, word.width-3), 1)
        self.assertEqual(s.bit(word, word.width), 0)

    def test_huge(self):
        for k in (0, 4, 500):
            unit = s.Lit("110010")
            word = s.Copies(1 << k, unit)
            self.assertEqual(len(s.encode(word)), len(s.encode(unit))+2*k+5)
            self.assertEqual(s.bit(word, (6 << k)-2), 1)
            self.assertEqual(s.bit(word, 6 << k), 0)
            self.assertEqual(len(s.encode(s.operand(1, 0, 1, word))), len(s.encode(word))+36)

    @skipUnless(EXE.is_file(), "build orbit_fast for the physical test")
    def test_physical(self):
        for a, b, c in product(range(2), repeat=3):
            word = s.operand(a, b, c, s.Copies(1 << 180, s.Lit("1001011")))
            _, visits = s.replay(s.decode(s.encode(word)), 32)
            self.assertEqual(visits[0], (a, b, c, b if c else 1-a))

    @skipUnless(EXE.is_file(), "build orbit_fast for the physical test")
    def test_clip(self):
        for n in (1, 2, 11, 67):
            # Invert exactly the first excluded site. It is in the last output cone.
            head = s.prefix(s.Copies(3*n, s.Lit("1101000")), 21*n)
            word = s.Join(s.Lit(head), s.Lit("101111"))
            _, short = sample(s.launch(word, 21*n), s.windows(n))
            _, full = sample(s.launch(word, word.width), s.windows(n))
            self.assertEqual(short, full)

    @skipUnless(EXE.is_file(), "build orbit_fast for the physical test")
    def test_latch(self):
        tail = s.Copies(1 << 128, s.Lit("01011001"))
        for u, v, d, e in product(range(2), repeat=4):
            x = s.latch_input(u, v, d, e, tail)
            self.assertEqual(len(s.encode(x)), 201+len(s.encode(tail)))
            self.assertEqual(x.width, tail.width+180)
            _, visits = s.latch_replay(s.decode(s.encode(x)), 24)
            y = u & v
            z = (1-y) & d
            self.assertEqual((visits[0].a, visits[0].out, visits[1].out),
                             (y, z, (1-z) & e))

    @skipUnless(EXE.is_file(), "build orbit_fast for the physical test")
    def test_latch_clip(self):
        x = s.latch_input(1, 0, 1, 0, s.Copies(10000, s.Lit("1001011")))
        for k in (1, 2, 3, 16, 47):
            _, limited = sample(s.latch_row(x, k), s.latch_windows(k))
            _, longer = sample(s.latch_row(x, k, extra=256), s.latch_windows(k))
            self.assertEqual(limited, longer)
