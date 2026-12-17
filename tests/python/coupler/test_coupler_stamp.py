import itertools
import unittest

from research.coupler.afterimage.coupler_afterimage import yard
from research.coupler.seal.coupler_seal import raw
from research.coupler.stamp.coupler_stamp import read, serial, suffix


class StampTests(unittest.TestCase):
    def test_segment(self):
        for label in ("", "0", "11", "101101", "110011"*6):
            bits = serial(label)
            data = yard(raw(label)).data[1:]
            self.assertEqual("".join(str(x) for x in suffix(bits)), data[::-1])
            self.assertEqual(read(bits[:-1]), None)
            self.assertEqual(read(bits+"010"), (label, len(bits)))

    def test_code(self):
        words = ["".join(x) for n in range(6) for x in itertools.product("01", repeat=n)]
        messages = [serial(w) for w in words]
        for i, w in enumerate(words):
            self.assertEqual(len(messages[i]), 8*len(w)+58)
            self.assertEqual(read(messages[i]), (w, len(messages[i])))
            for j in range(i+1, len(words)):
                self.assertFalse(messages[j].startswith(messages[i]))
