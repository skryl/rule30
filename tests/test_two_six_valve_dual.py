from itertools import product
from unittest import TestCase

from research.two_ray.overview.two_ray import State
from research.two_six.overview.two_six import gate, initial, select
from research.two_six.log.two_six_log import encode
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_dual.two_six_valve_dual import SYMBOL, boot, capture, command, compile_row, trace
from research.two_six.valve_loader.two_six_valve_loader import receive


class SixValveDualTest(TestCase):
    def test_encoding(self):
        self.assertEqual(sorted(SYMBOL), list(range(6)))
        for d, code in enumerate(SYMBOL):
            self.assertEqual(code & 1, d % 2 != 0)
            self.assertEqual(code >> 2, d % 3 == 0)
        p = (("decX", 1, 0), ("decY", 0, 1))
        for pc, x, y in product(range(2), range(4), range(4)):
            state = State(pc, x, y)
            _, ds = initial(p, state)
            key = receive(compile_row(p, state)).key
            self.assertEqual(key, encode(p, (pc, tuple(SYMBOL[d] for d in ds))))
            self.assertEqual(len(key), len(encode(p, (pc, ds))))

    def test_one_read(self):
        class Probe:
            def raw(self, i):
                hits.append(i)
                return (code >> (i-27)) & 1

        for d, code in enumerate(SYMBOL):
            for op, addresses in [(("decX", 2, 3), [27]), (("decY", 2, 3), [29]),
                                  (("incX", 2), []), (("incY", 3), []), (("halt",), [])]:
                hits = []
                self.assertEqual(command(Probe(), (op,), 0, 27), select((op,), 0, d))
                self.assertEqual(hits, addresses)

    def test_all_arithmetic(self):
        r = compile_row((("incX", 0),), State(0, 1, 2))
        for mode in ("stay", "twice", "third", "triple", "half"):
            for a, b, c in product(range(6), repeat=3):
                lag, result = capture(r, mode, SYMBOL[a], SYMBOL[b], SYMBOL[c])
                self.assertEqual(result, SYMBOL[gate(mode, a, b, c)])
                self.assertLessEqual(lag, 863)
                r = after(r, lag+1)

    def test_loader(self):
        for op, x, y in product(("decX", "decY"), range(2), range(2)):
            p = ((op, 0, 0),)
            _, u = boot(compile_row(p, State(0, x, y)))
            tr = trace(u.port)
            i = u.offset+3*u.first
            self.assertEqual((tr.raw(i), tr.raw(i+2)), (x == 0, y > 0))
            self.assertEqual(u.command, select(p, 0, (2**x * 3**y) % 6))

    def test_physical_append(self):
        p = (("incY", 0),)
        reader, u = boot(compile_row(p, State(0, 0, 0)))
        dest = reader.dest
        i = u.port.width
        b, c = u.operands(trace(u.port), 0)
        self.assertEqual((b, c), (SYMBOL[1], SYMBOL[0]))
        port, d = reader.digit(u.port, u.command[1], SYMBOL[0], b, c,
                               lambda tr: tr.letter(i), dest)
        self.assertEqual(d, SYMBOL[3])
        self.assertEqual(trace(port).letter(i+3), 7)
        self.assertEqual(command(trace(port), (("decY", 0, 0),), 0, i), (0, "third"))
