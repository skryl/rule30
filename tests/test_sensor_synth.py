import unittest

from research.general.sensor_synth import sensor_synth as synth


class SensorPrograms(unittest.TestCase):
    def test_all_eight_rounds(self):
        words = set()
        for code in range(256):
            word = synth.compile_byte(code)
            self.assertLess(word, 1 << 13)
            words.add(word)
            target = [(code >> i) & 1 for i in range(8)]
            self.assertEqual(synth.matched(word, target), 8)
        self.assertEqual(len(words), 256)
        self.assertEqual(synth.compile_byte(179), 0x81)

    def test_two_distant_cells(self):
        for a, b in ((0, 0), (0, 1), (1, 0), (1, 1)):
            word, outputs = synth.half_adder(a, b)
            self.assertEqual(word ^ synth.ADDER, (a << 5651) + (b << 5691))
            self.assertEqual(outputs[:63], [0]*63)
            self.assertEqual(outputs[63:66], [a ^ b, a & b, 1 - a*b])
            self.assertEqual(synth.matched(word, outputs), 72)
