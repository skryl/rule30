import unittest

from research.double_relay_bobbin_track.origin import double_relay_bobbin_track_origin as origin
from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import Program, Row, words


class OriginTests(unittest.TestCase):

    def test_seed_and_pulse(self):
        for program in (Program(("",)), Program(("0",))):
            header, age = origin.start(program, "")
            n = age+32
            measured = list(origin.samples(header, age, n))
            true = [(a, a | b) for a, b in Row(header, age).cone(0, 1, n-1)]
            self.assertEqual(measured, true)
            self.assertEqual([t for t, b in enumerate(origin.pulse(measured)) if b], [age])

    def test_inverse(self):
        # Exhaust every six-cell western pattern and both eastern choices.
        for word in words(7):
            if len(word) != 7:
                continue
            stream = [(a, a | b) for a, b in Row(word, -5).cone(0, 1, 5)]
            self.assertEqual(origin.triangle(stream), int(word[:6], 2))

    def test_unknown_ordinal(self):
        for w in words(5):
            for v in words(3):
                for n in range(8):
                    h = launch(3*n, v)-launch(0, w)
                    if h >= 0:
                        self.assertEqual(origin.rank(h), n)
                        self.assertEqual(origin.prior(h), w[:n])

    def test_spurious_and_real(self):
        self.assertEqual(origin.replay("0", "1", 0, 1),
                         (origin.Check(64, 0, "0"), 224))
        self.assertEqual(origin.replay("1", "", 1, 2),
                         (origin.Check(32, 1, "1"), 256))
        self.assertEqual(origin.replay("00", "", 2, 3),
                         (origin.Check(864, 2, "00"), 2048))


if __name__ == "__main__":
    unittest.main()
