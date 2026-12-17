import unittest

from research.double_relay.bobbin_weave_counter.double_relay_bobbin_weave_counter import (
    EXAMPLE, State, code, decode, encode, flag, instruction, kind, output, read, step,
)


class WeaveCounterTests(unittest.TestCase):
    def test_full_alphabet(self):
        table = (("incX", 1), ("incY", 2), ("decX", 3, 2), ("decY", 1, 4), ("halt",))
        for i in range(1280*len(table)):
            c = decode(i)
            self.assertEqual(code(c), i)
            self.assertEqual(c.pc, i//1280)
            self.assertIsInstance(flag(table, c), bool)
            for b in (False, True):
                v = output(table, b, c)
                expected = {"halt": 0, "localStep": 2}.get(kind(table, c), 1)
                self.assertEqual(len(v), expected)
                for d in v:
                    self.assertLess(code(d), 1280*len(table))
                    self.assertEqual(decode(code(d)), d)
        self.assertEqual(tuple(map(code, encode(State(0, 0, 1)))), (170, 90))

    def test_all_instructions(self):
        for op in ("incX", "incY", "decX", "decY", "halt"):
            args = {"i": (1,), "d": (1, 2), "h": ()}[op[0]]
            table = ((op, *args), ("halt",), ("halt",))
            for k in range(3):
                n = 2 << k
                for x in range(n):
                    for y in range(n):
                        s = State(0, x, y)
                        u = encode(s, k)
                        self.assertEqual(read(u), s)
                        passes, v = instruction(table, u)
                        if op == "halt":
                            self.assertEqual((passes, v), (1, ()))
                            self.assertEqual(step(table, v), ())
                            continue
                        jump = (op == "decX" and not x) or (op == "decY" and not y)
                        self.assertEqual(passes, 2 if jump else 2+3*(k+2))
                        self.assertEqual(v, encode(s.step(table), k+1))

    def test_bit_passes(self):
        table = (("incX", 0),)
        u = encode(State(0, 13, 9))
        self.assertEqual([i for i, c in enumerate(u) if c.x], [11])
        u = step(table, step(table, u))
        self.assertEqual(len(u), 32)
        for d in range(5):
            self.assertEqual(u[0].phase, "split")
            self.assertEqual([i for i, c in enumerate(u) if flag(table, c)],
                             list(range(0, 32, 1 << d)))
            u = step(table, u)
            self.assertEqual([c.digit for c in u], [bool(i >> d & 1) for i in range(32)])
            self.assertEqual(any(flag(table, c) for c in u), bool(13 >> (4-d) & 1))
            u = step(table, u)
            self.assertEqual([i for i, c in enumerate(u) if flag(table, c)],
                             [16] if d == 4 else [])
            u = step(table, u)
        self.assertEqual(read(u), State(0, 14, 9))

    def test_transfer(self):
        word = encode(State(0, 2, 0))
        times = [0]
        while word:
            s = read(word)
            passes, word = instruction(EXAMPLE, word)
            if word:
                self.assertEqual(read(word), s.step(EXAMPLE))
            else:
                self.assertEqual(EXAMPLE[s.pc], ("halt",))
            times.append(times[-1]+passes)
        self.assertEqual(times, [0, 11, 25, 42, 62, 64, 90, 91])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            encode(State(0, 4, 2), 1)
        with self.assertRaises(ValueError):
            read(encode(State(0, 0, 0))*2)
        u = encode(State(0, 0, 1))
        v = step(EXAMPLE, u)
        with self.assertRaisesRegex(ValueError, "mixed"):
            step(EXAMPLE, u+v)
        with self.assertRaisesRegex(ValueError, "multiple"):
            step(EXAMPLE, v+v)
        with self.assertRaisesRegex(ValueError, "odd"):
            step(EXAMPLE, (u[0]._replace(phase="split"),))
