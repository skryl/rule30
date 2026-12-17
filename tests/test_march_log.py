import unittest

from research.march.log.march_log import program, read, replay


class LogTests(unittest.TestCase):
    def test_one_row(self):
        samples = []
        for i in range(8):
            answer = f"{i:03b}"
            _, state, bits = replay(answer)
            self.assertEqual(state, (1-(i & 1), i.bit_count() % 2))
            samples.append(bits)
        self.assertEqual(samples, ["101", "100", "111", "110", "011", "010", "001", "000"])
        self.assertEqual(read(samples[6]), "110")

    def test_fixed_exterior_and_reference(self):
        self.assertEqual(replay("10", 1, 1, full=True)[1:], replay("10", 1, 1, "python")[1:])
        for a in (0, 1):
            for b in (0, 1):
                self.assertEqual(read(replay("01", a, b)[2], a, b), "01")

    def test_program(self):
        self.assertEqual(program("000", 0), "c33")
        self.assertEqual(program("110", 0), "33c")
        for bad in ("", "c"):
            with self.assertRaises(ValueError):
                program(bad, 0)
        with self.assertRaises(ValueError):
            read("x")
