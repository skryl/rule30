from unittest import TestCase

from research.compass_bell.aperture.compass_bell_aperture_trial import compare, launches
from research.general.rule30.rule30 import words


class TestBellApertureTrial(TestCase):
    def test_writes(self):
        for w in words(5):
            for i, bit in enumerate(w):
                _, _, _, _, due, normal, trial = compare(w, i)
                self.assertEqual(normal, due if bit == "1" else None)
                self.assertEqual(trial, due+3*int(bit))
                if bit == "1":
                    break

    def test_independent(self):
        for w, i in (("00101", 2), ("00001", 3), ("00000", 4)):
            self.assertEqual(compare(w, i)[1:], compare(w, i, "python")[1:])
        for w, i in (("", 0), ("0", -1), ("0", 1), ("100", 1)):
            with self.assertRaises(ValueError):
                compare(w, i)


    def test_launches(self):
        for w in words(5):
            _, source, hits = launches(w)
            if "1" in w:
                self.assertEqual(source, 5*len(w)+5*w.index("1")+9)
                self.assertEqual(hits, [6*source+1])
            else:
                self.assertIsNone(source)
                self.assertEqual(hits, [])
