import random
import unittest
from collections import Counter

from research.motor.loop import motor_loop as loop
from research.quick_library.steer_word import quick_library_steer_word as motor


class MotorLoop(unittest.TestCase):
    def test_all_first_codes(self):
        values = Counter()
        for i in range(4096):
            w = loop.load(i)
            v = motor.advance(w)
            self.assertFalse(motor.trigger(w))
            self.assertFalse(motor.trigger(v))
            self.assertEqual(v % (1 << 54), loop.FRAME % (1 << 54))
            self.assertEqual(loop.symbol(i), v >> 54 & 255)
            values[loop.symbol(i)] += 1
        self.assertEqual(values, dict(zip(loop.SYMBOLS, (23, 2624, 192, 544, 361, 320, 32))))

    def test_extra_bits(self):
        for code, count, allowed in [(5, 3, {3}), (133, 1, {1}), (181, 5, {6, 28})]:
            got = set()
            for x in range(4096):
                if loop.symbol(x) != code:
                    continue
                for k in range(1 << count):
                    y = motor.advance(loop.load(x + (k << 12)))
                    got.add((y >> 62) % (1 << count))
            self.assertEqual(got, allowed)

    def test_return_and_recovery(self):
        rng = random.Random(2205)
        for n in list(range(90)) + [193, 509]:
            x = rng.getrandbits(n)
            u = motor.advance(motor.advance(loop.load(x)))
            self.assertEqual(u & loop.MASK == loop.FRAME, loop.enabled(x))
            y = loop.payload(x)
            self.assertEqual(u >> 62, y)
            self.assertEqual(y.bit_length(), x.bit_length()+20)
            self.assertEqual(loop.previous(y), x)

    def test_twenty_three_returns(self):
        xs, codes = zip(*loop.trace(0x4AF0, 40))
        self.assertEqual(len(xs), 24)
        self.assertEqual(codes[-1], 0x5D)
        self.assertEqual([i for i, q in enumerate(codes) if q == 5], [1, 7])
        self.assertEqual(codes.count(0x35), 21)
        self.assertEqual(xs[-1].bit_length(), 15+23*20)
        # Observe the whole head, word and monitor during the same run.
        self.assertEqual(motor.replay(loop.load(xs[0]), 48)[1:], (None, None))

    def test_ordinary(self):
        for a in (0, 1):
            for b in (0, 1):
                r = loop.replay(a, b)
                self.assertEqual(r.inputs, f"{a}{b}")
                self.assertEqual(r.nand, int(not (a and b)))
                self.assertEqual(r.stored, int(a and not b))
                self.assertEqual(r.second_reset, not r.stored)
                self.assertEqual(r.first_report, 351 if r.stored else None)

    def test_single_cell_diagnostics(self):
        for a in (0, 1):
            for b in (0, 1):
                v = loop.replay(a, b, edit=(22, 113))
                self.assertEqual(v.second_reset, bool(v.stored))
                e = loop.replay(a, b, edit=(11, 109))
                self.assertEqual(e.stored, a & b)
                if (a, b) == (1, 0):
                    self.assertTrue(e.second_reset)
                    self.assertIsNone(e.first_report)
                    self.assertIsNone(v.first_report)

    def test_suffix(self):
        rng = random.Random(3535)
        for a in (0, 1):
            for b in (0, 1):
                for tail in (1, rng.getrandbits(431)):
                    result = loop.replay(a, b, tail)
                    self.assertEqual(result.stored, a & (1-b))
                    self.assertEqual(result.second_reset, not result.stored)
                    self.assertEqual(loop.replay(a, b, tail, edit=(22, 113)).second_reset,
                                     bool(result.stored))

    def test_bad_arguments(self):
        for fn in (loop.load, loop.payload, loop.previous):
            with self.assertRaises(ValueError):
                fn(-1)
        with self.assertRaises(ValueError):
            loop.previous(0)
        with self.assertRaises(ValueError):
            loop.arguments(2, 0)
        with self.assertRaises(ValueError):
            list(loop.trace(0, 0))
        with self.assertRaises(ValueError):
            loop.replay(0, 1, edit=(11, 108))


if __name__ == "__main__":
    unittest.main()
