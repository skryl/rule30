from unittest import TestCase, skipUnless

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.watch_head_canal.wire_full.watch_head_canal_wire_full import (
    EXE, INVERSE, PACKET, Q, SAFE, WALL, WORDS, changes, expected,
    install, payload, replay, trials,
)


class WireDetector(TestCase):
    def test_words(self):
        self.assertEqual(len(set(trials())), 24)
        for w in WORDS:
            p, a, b = w
            s = Program((p, "", "")).states(a+b, 4)
            self.assertEqual(expected(w) is not None,
                             any(i == 2 and v.startswith("1") for i, v in s))
            for k, j in enumerate((37, 33, 27)):
                v = w[:k]+str(int(w[k]) ^ 1)+w[k+1:]
                self.assertEqual(payload(w) ^ payload(v), 1 << j)
        for w in ("", "01", "222", "0111"):
            with self.assertRaises(ValueError):
                payload(w)
        with self.assertRaises(ValueError):
            changes("011", "birth")

    def test_program_diagnostics(self):
        self.assertEqual([expected(w, "raw") for w in WORDS],
                         [None, 1912350, 1912038, 1912025, None, 1912246, None, None])
        for w in WORDS:
            v = str(1-int(w[0]))+w[1:]
            self.assertEqual(expected(w, "exchange"), expected(v))
        self.assertEqual(changes("110", "swapped"), ((3080, Q+3107), (3144, Q+3163)))
        self.assertEqual(changes("111", "swapped"), ((3080, Q+3107), (3272, Q+3289)))

    @skipUnless(EXE.is_file() and INVERSE.is_file(), "requires both native runners")
    def test_physical_transfer(self):
        for w in WORDS:
            _, r = install(w)
            self.assertEqual((r.start, len(r.data), r.left, r.right), (1, 601745, WALL, "0"))
            v = str(1-int(w[0]))+w[1:]
            _, other = install(v)
            q = [(7, Q+23, 22), (8, Q, 58), (3272, Q+3272, 45)]
            _, original = sample(r, q, flips=changes(w, "exchange"))
            _, switched = sample(other, q)
            p, a, b = map(int, w)
            self.assertEqual([int(original[0][j-23]) for j in (23, 36, 39, 40, 44)],
                             [b, a, p & a, p ^ a, p])
            self.assertEqual(original[1:], switched[1:])
            differing = {Q+23+j for j, (x, y) in enumerate(zip(original[0], switched[0]))
                         if x != y}
            self.assertEqual(differing, {i for _, i in changes(w, "exchange")})

    @skipUnless(EXE.is_file() and INVERSE.is_file(), "requires both native runners")
    def test_contact(self):
        for w, edit in [*trials(), *((w, "exchange") for w in WORDS)]:
            with self.subTest(w=w, edit=edit):
                _, _, _, _, z, hit = replay(w, edit, 5, preview=True)
                self.assertEqual(hit, expected(w, edit, 5))
                self.assertIn(z, SAFE if hit is None else {PACKET})
