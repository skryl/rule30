import unittest

from research.double_relay_bobbin_track.leak import double_relay_bobbin_track_leak as leak
from research.general.rule30.rule30 import words


class LeakTests(unittest.TestCase):
    def test_two_generated_answers(self):
        rules = ("00001", "00000")
        for word, answer in (("10", (379, 1)), ("01", (249, 0))):
            self.assertEqual(leak.verify(word, rules, 6), answer)
            self.assertEqual(leak.verify(word, rules, 6, loss=lambda i: int(i == 2)),
                             (answer[0]+256, answer[1]))

    def test_original_digit_breaks_the_prediction(self):
        t, x = leak.verify("0000000", ("",), 6)
        u, y = leak.verify("0000001", ("",), 6)
        self.assertEqual((t, u), (253, 253))
        self.assertEqual((x, y), (0, 1))

    def test_round_trip(self):
        phases = {}
        for w in words(4):
            for rules in (("",), ("10", "00"), ("010", "11")):
                for k in range(8):
                    for extra in (0, 2):
                        t, b = leak.verify(w, rules, k, loss=lambda j: extra if j == k else 0)
                        if k >= len(w):
                            phase = (k, t % (1 << (k+2)))
                            pair = (leak.number(w), b)
                            self.assertEqual(phases.setdefault(phase, pair), pair)

    def test_unknown_misses(self):
        # Same appointment, same input, different remaining numerals.
        t, b = leak.verify("1", ("101",), 1)
        u, c = leak.verify("1", ("1",), 1, loss=lambda j: 2 if j == 0 else 0)
        self.assertEqual((t, b), (u, c))
        self.assertEqual((leak.current(1, t), leak.current(1, u, 2)), (5, 1))


if __name__ == "__main__":
    unittest.main()
