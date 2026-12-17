from itertools import product
import unittest

from research.watch_head_canal.unison import watch_head_canal_unison as u


class UnisonTests(unittest.TestCase):
    def test_header(self):
        self.assertEqual(u.digits(u.SEED >> 1, 21), u.RAW)
        self.assertEqual(u.walk(u.SEED, u.PERIOD), u.SEED)
        self.assertEqual([u.tap(j) for j in range(9)], [-2, -3, -5, -9, -10, -12, -16, -18, -19])
        self.assertEqual([u.offset(j) for j in range(9)], [0, 0, 4, 12, 28, 60, 60, 188, 188])

    def test_contacts(self):
        for k in range(3):
            for n in range(4):
                for w in product("01", repeat=n):
                    tape = "".join(w)
                    pair = u.witness(8, k, tape)
                    self.assertEqual(pair == (0, 0), not tape)
                    if tape:
                        self.assertEqual(pair[0], int(tape[0]))
                    self.assertEqual(u.witness(3*k+2, k, tape), pair)
        self.assertEqual([p for t, w, p in u.sequence("", 3)], [(0, 1), (0, 0), (0, 0)])

    @unittest.skipUnless(u.EXE.is_file(), "make orbit_fast")
    def test_native(self):
        for backend in ("scalar", "auto"):
            self.assertEqual(u.direct(backend)[1], list("0100"))

    def test_false_candidate(self):
        for k in (23, 24, 57):
            a, b = u.collision(k)
            self.assertEqual(a-b, 939552768)
            self.assertEqual(a % 11, b % 11)
            self.assertNotEqual(a % 13, b % 13)
            for bits, t in zip(("00", "11"), (a, b)):
                self.assertEqual(u.age(0, u.load(bits))+t//u.PERIOD, 1 << (3*k))
        self.assertEqual(len(list(u.SOURCE.states(u.load("00"), 40))), 24)
        self.assertTrue(list(u.SOURCE.states(u.load("11"), 40))[-1][1])


if __name__ == "__main__":
    unittest.main()
