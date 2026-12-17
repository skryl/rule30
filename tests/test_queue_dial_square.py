import unittest

from research.queue_dial.square.queue_dial_square import INPUTS, MASKS, code, diagnostic, replay, source


class DialSquareTest(unittest.TestCase):
    def test_literal(self):
        for word in INPUTS:
            z = code(word)
            self.assertEqual(z >> 16 & 1, int(word[1]))
            self.assertEqual(z >> 27 & 1, int(word[-1]))
            self.assertEqual(z & ~((1 << 16) | (1 << 27)), 0x7402469C)
        self.assertEqual([m.bit_count() for m, _ in MASKS], [11, 11])
        with self.assertRaises(ValueError):
            code("01")

    def test_positive(self):
        for w, t, e in (("010", 33, 57), ("0001", 61, 109)):
            self.assertEqual(source(w)[-2:], [("0", t), ("", e)])
            self.assertEqual(replay(w)[1:], ([t, e], e+228))

    def test_negative(self):
        for w in ("011", "0010"):
            self.assertEqual([p for p, _ in source(w)[2:4]], ["10", "010"])
            self.assertEqual(replay(w)[1:], ([None, None], None))
            with self.assertRaises(ValueError):
                diagnostic(w)

    def test_veto(self):
        self.assertEqual(diagnostic("010"), (33, 57))
        self.assertEqual(diagnostic("0001"), (61, 78))
        for w in ("010", "0001"):
            self.assertEqual(replay(w, edit=True)[1:], ([None, None], None))
