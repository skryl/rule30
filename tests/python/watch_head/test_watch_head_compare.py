import itertools
import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head.balances.watch_head_balances import decode
from research.watch_head.compare.watch_head_compare import ANSWER, Case, PERIOD, WRITE, replay, rewind, seed


def small():
    for a, gap, x, y, z in itertools.product((1, 3), (0, 1, 2), (0, 1), (0, 1), (0, 1)):
        yield Case(a, a+gap-1, x, y, z)


class Equality(unittest.TestCase):
    def test_inverse(self):
        for n in (1, 9, 31, 157):
            word = (1 << (n-1)) | 1
            x = rewind(word, n)
            for _ in range(PERIOD):
                x ^= (x >> 1) | (x >> 2)
            self.assertEqual(x, word)

    def test_old_and_new_values(self):
        for c in small():
            x = seed(c)
            self.assertEqual(decode(x), c.before)
            self.assertEqual(c.before.step(), c.after)
            self.assertEqual((c.before.a, c.before.b+1), (c.after.a, c.after.b))
            self.assertEqual(c.equal, c.after.a == c.after.b)

    def test_unmodified(self):
        for c in small():
            _, (r, x, y, z) = replay(c)
            self.assertEqual(r, c.a == c.b+1)
            self.assertEqual((x ^ c.x, y ^ c.y), (1-r, r))
            self.assertEqual(z, c.z ^ (c.y if r else c.x))

    def test_post_write_single_site(self):
        for c in small():
            _, plain = replay(c)
            for bit in ("x", "y"):
                _, edited = replay(c, flip=bit)
                self.assertEqual(plain[:3], edited[:3])
                self.assertEqual(plain[3] ^ edited[3], int(bit == "xy"[c.equal]))

    def test_b_and_comparison_sites(self):
        for c in small():
            _, plain = replay(c)
            _, switch = replay(c, flip="compare")
            self.assertEqual(plain[0] ^ switch[0], 1)
            self.assertEqual(switch[1:3], (plain[1] ^ 1, plain[2] ^ 1))
            if c.equal:
                self.assertEqual(replay(c, flip="b")[1][:3], switch[:3])

    def test_both_replaced(self):
        for c in (Case(1, 0, 1, 1), Case(1, 1, 1, 1)):
            # A diagnostic continuation at the literal two-record handoff.
            # Everything outside these nine cells is outside the read cone.
            _, (word,) = sample(seed(c), [(c.contact+10, WRITE-1, 9)])
            for x, y in itertools.product((0, 1), repeat=2):
                changed = Row(word[0]+f"{x}{y}"+word[3:], WRITE-1)
                _, (answer,) = sample(changed, [(4, ANSWER, 1)])
                self.assertEqual(int(answer), 1 ^ (y if c.equal else x))

    def test_full_distance(self):
        # These have the same control and parity bits. Their comparison differs.
        p, q = Case(9, 8, 0, 1), Case(9, 10, 0, 1)
        self.assertEqual(p.before.bits, q.before.bits)
        self.assertEqual(p.after.bits, q.after.bits)
        self.assertEqual(replay(p)[1], (1, 0, 0, 1))
        self.assertEqual(replay(q)[1], (0, 1, 1, 0))

    def test_python(self):
        for c in (Case(1, 0, 1, 0), Case(1, 1, 1, 0, 1)):
            self.assertEqual(replay(c, backend="python")[1], replay(c)[1])

    def test_domain(self):
        for args in ((0, 0, 1, 1), (2, 1, 1, 1), (5, 3, 1, 1), (1, 2, 0, -1)):
            with self.assertRaises(ValueError):
                Case(*args)
        with self.assertRaises(ValueError):
            replay(Case(1, 1, 0, 0), flip="b")
