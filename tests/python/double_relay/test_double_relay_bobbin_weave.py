import random
import unittest

from research.double_relay.bobbin_weave.double_relay_bobbin_weave import Machine, PREFIX, encode, initial_word, instructions, track
from research.general.rule30.rule30 import words


class WeaveTests(unittest.TestCase):
    def test_transducers(self):
        rng = random.Random(87153)
        samples = tuple(words(3))
        for mask in range(16):
            emissions = [rng.choice(samples) for _ in range(8)]
            m = Machine(lambda p, a: (mask >> (2*p+a)) & 1,
                        lambda p, q, a: emissions[4*p+2*q+a])
            self.assertEqual(len(m.program.rules), 8)
            for p in (0, 1):
                for u in words(3):
                    self.assertEqual(m.turn(p, u), m.replay(p, u))
        self.assertEqual(encode("01"), "1000000001000000")
        for p in (0, 1):
            silent = Machine(lambda p, a: 1, lambda p, q, a: "")
            self.assertEqual(silent.replay(p, "110"), (1-p, ""))

    def test_growing_word(self):
        tape = "1001"
        p = 0
        goal = instructions(tape, 4)
        for b in goal:
            q, v = PREFIX.replay(p, tape)
            self.assertEqual(len(v), len(tape)*(3+2*p))
            self.assertEqual(q, int(b))
            self.assertEqual(q, p ^ (tape.count("1") & 1))
            p, tape = q, v

    def test_all_prefixes(self):
        for p in (0, 1):
            for goal in words(5):
                u = initial_word(goal, p)
                self.assertEqual(len(u), len(goal))
                self.assertEqual(instructions(u, len(u), p), goal)
                q = p
                for b in goal:
                    q, u = PREFIX.turn(q, u)
                    self.assertEqual(q, int(b))

    def test_large_algebraic_inverse(self):
        rng = random.Random(161)
        for n in (31, 32, 65, 128, 253):
            w = "".join(rng.choices("01", k=n))
            for p in (0, 1):
                self.assertEqual(initial_word(instructions(w, n, p), p), w)
                self.assertEqual(instructions(initial_word(w, p), n, p), w)
        self.assertEqual(initial_word("11010010"), "11011111")
        self.assertEqual(instructions("11011111", 24), "110100101101111110010010")

    def test_track(self):
        rng = random.Random(208)
        for pattern in ("", "1", "110", "11001"):
            m = track(pattern)
            for h in range(4):
                stride = 1 << (h+2)
                for t in range(4):
                    u = "".join(rng.choices("01", k=stride*t+stride//4))
                    selected = u[stride//2::stride]
                    self.assertEqual(len(selected), t)
                    x = 0, u
                    for _ in range(h):
                        x = m.replay(*x)
                        self.assertEqual(x[0], 0)
                    x = m.replay(*x)
                    self.assertEqual(x, (1, u[::stride//2]))
                    self.assertEqual(m.replay(*x), (0, selected.replace("1", pattern)))
            for n in range(32):
                for p in (0, 1):
                    x = p, "0"*n
                    for _ in range(n.bit_length()+2):
                        x = m.turn(*x)
                    self.assertEqual(x[1], "")


if __name__ == "__main__":
    unittest.main()
