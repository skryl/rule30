"""Physical and arithmetic replay for the delayed appendant queue."""

import itertools
import unittest

from research.general.orbits.orbits import EXE, sample
from research.track.spool import quotient_delay as q


def after(x, n):
    for _ in range(n):
        x = q.tick(x)
    return x


def bit(x, i):
    return (x >> i) & 1


def bits(width):
    return map("".join, itertools.product("01", repeat=width))


class QuotientDelay(unittest.TestCase):
    def test_ordered_holes(self):
        rules = ["", "0", "10", "001", "00", "1"]
        for phase in range(len(rules)):
            for n in range(8):
                widths = set()
                for w in bits(n):
                    code = q.ordered(rules, w, phase)
                    expected = "".join(rules[(phase+j) % len(rules)]
                                       for j, b in enumerate(w) if b == "1")
                    self.assertEqual(q.decode(rules, n, q.delay(code), phase), expected)
                    self.assertEqual(q.delay(code) == 0, expected == "")
                    self.assertEqual([not b for _, b in code], [a == "1" for a in w])
                    widths.add((q.age(code), q.width(code), tuple(k for k, _ in code)))
                self.assertEqual(len(widths), 1)

    def test_register(self):
        word = 3748
        for t in range(1088):
            self.assertEqual(q.dial(t), word)
            word = q.tick(word | (q.pair(18+t) << 12)) & 4095
        self.assertEqual(word, 3748)
        for d in range(16):
            w = q.dial(3060*d)
            a, b, c, z = [bit(d, i) for i in range(4)]
            self.assertEqual([bit(w, i) for i in (6, 4, 3, 0)], [a, b, c, z])
            at8 = after(w | (q.CODE["low"][1] << 12), 8)
            self.assertEqual([bit(at8, i) for i in (3, 4, 6)], [c, b, 1-a])
            self.assertEqual(bit(after(at8, 5), 2), b if c else a)
            self.assertEqual(bit(after(at8 ^ 8, 5), 2), a if c else b)
            self.assertEqual(bit(after(at8, 7), 0), 1 ^ z ^ (b & c))

    def test_two_live_pops(self):
        rules = ["1", "1", "00", "10", "0", "101"]
        for a, b in itertools.product("01", repeat=2):
            for suffix in bits(3):
                w = a+b+"1"+suffix
                code = q.compact(rules, w)
                rest = q.delay(q.ordered(rules, w[2:], phase=2))
                self.assertEqual(q.delay(code), 3*int(a)+11*int(b)+16*rest)
                appends = "".join(s for s, x in zip(rules, w, strict=True) if x == "1")
                first, second = map(int, appends[:2])
                plate = q.dial(3060*q.delay(code))
                for flip in (0, 1):
                    y = plate ^ (flip << 4)
                    u, v = first ^ flip, second ^ flip
                    self.assertEqual([bit(after(y, t), 4) for t in range(4)], [u, 1-u, v, 1-v])
                    self.assertEqual(bit(q.tick(after(y, 2) ^ 16), 4), v)

    def test_layout(self):
        for code in ([], [(0, 0)], [(0, 1), (0, 0)], [(1, 1)]):
            self.assertEqual((24+q.age(code)) % 34, 18)
            raw = q.signal(code)
            end = q.width(code) + 2521
            for length, word in q.chunks(code):
                end -= length
                self.assertEqual((raw >> end) & ((1 << length)-1), word)
            self.assertEqual(end, 0)
            self.assertEqual(q.board(code), (raw << 12) | q.dial(-q.age(code)))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for full-orbit replay")
    def test_charged_orbit_and_mark(self):
        early, late = [(1, 1)], [(1, 0)]
        self.assertEqual(q.arrival(late)-q.arrival(early), 3060)
        results = []
        for code in (early, late):
            _, marks = q.replay(code)
            b = code[0][1]
            self.assertEqual(marks[:3], list(map(str, (b, 1-b, b))))
            target = (q.CODE["low"][1] << 12) | q.dial(3060*(1-b))
            self.assertEqual(int(marks[3][::-1], 2), target)
            self.assertEqual(marks[-2], str(1-b))
            results.append(marks)
        t, x, _ = q.probes(early)[2]
        _, changed = sample(q.initial(early), q.probes(late), flip=(t, x))
        self.assertEqual(changed[:3], results[0][:3])
        self.assertEqual(changed[3:], results[1][3:])


if __name__ == "__main__":
    unittest.main()
