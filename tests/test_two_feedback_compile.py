import unittest

from research.general.recurrent_program.recurrent_program import CLOCK, CODE
from research.two_feedback.overview.two_feedback_compile import compact, fast
from research.two_feedback.full.two_feedback_full import _build, _tape


class FeedbackCompileTest(unittest.TestCase):
    def test_existing_tape(self):
        qs = ("10", "01")
        d = 12+48*len(qs)
        self.assertEqual(compact(qs, d), _tape(qs))
        self.assertEqual(fast(qs, d), _build(qs, d, False))

    def test_codes_and_stripe(self):
        # Recover the complete chronology from a left patch. The initial
        # right continuation is unrelated to the temporary blank packet.
        qs = ("00", "01", "10", "11")
        for passes, d in ((1, 0), (2, 1), (40, 4), (43, 5)):
            tape = fast(qs, d, passes)
            self.assertEqual(tape, fast(map(CODE.get, qs), d, passes))
            commands = []
            for q in qs:
                commands.extend([CODE[q]]+[CLOCK]*(passes-1))
            commands.extend([CLOCK]*d)
            m = len(commands)
            self.assertEqual(len(tape), 72*m)
            width = len(tape)
            z = (0x69619ABC << width) | int(tape[::-1], 2)
            for q in commands:
                width -= 19
                self.assertEqual((z >> width) & ((1 << 19)-1), q)
                for _ in range(13):
                    z ^= (z >> 1) | (z >> 2)
            self.assertEqual(width, 53*m)
            stripe = ("10"*width)[:width]
            self.assertEqual(z & ((1 << width)-1), int(stripe, 2))

    def test_odd_total_and_validation(self):
        self.assertEqual(fast((), 0), "")
        self.assertEqual(fast((), 7), fast((), 7, backend="python"))
        self.assertEqual(fast(("11",), 3, 2), fast(("11",), 3, 2, "python"))
        self.assertIsNone(compact(("01",), 1, 43))
        self.assertIsNotNone(compact(("01",), 52, 43))
        for qs, d, passes in ((("other",), 3, 4), ((-1,), 0, 1),
                              ((1 << 19,), 0, 1), ((), -1, 3), ((), 0, 0)):
            with self.assertRaises(ValueError):
                fast(qs, d, passes)
