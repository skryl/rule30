from unittest import TestCase

from research.compass_bell.five.compass_bell_aperture_five import ACT, WORDS, encode, formula, install, replay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class TestBellApertureFive(TestCase):
    def test_packets(self):
        for command in "ABC":
            left = install(command, bytes(4080+1536+1))
            for i in range(5):
                data = left+f"{WORDS[i]:0112b}"[::-1]+"110001101"
                row = Row(data, -4080, "0", "1")
                (_, (data,)) = sample(row, [(4080, 1, 112)], "python")
                self.assertEqual(int(data[::-1], 2), WORDS[ACT[command][i]])

    def test_formulas(self):
        self.assertEqual(formula(0, (0,)), "ABBBABCBB")
        self.assertEqual(formula(0, (1,)), "ABCCABCCC")
        self.assertEqual(formula(False, ()), "")
        self.assertEqual(replay("", backend="python").first, None)
        self.assertEqual(replay("", 3, backend="python").first, 91)

    def test_fixed_background(self):
        rows = [encode("", i) for i in range(5)]
        for i, row in enumerate(rows):
            self.assertEqual((row.start, row.left, row.right, len(row.data)),
                             (rows[0].start, rows[0].left, rows[0].right, len(rows[0].data)))
            self.assertEqual(row.data[-112:], f"{WORDS[i]:0112b}"[::-1])

    def test_bad_program(self):
        with self.assertRaises(ValueError):
            encode("D")
        with self.assertRaises(ValueError):
            encode("", 5)
