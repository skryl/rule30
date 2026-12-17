from itertools import product
import unittest

from research.compass_bell_seven_sound.population.compass_bell_aperture_seven_sound_population import bracket, check, controls, raw, toy


class Population(unittest.TestCase):
    def test_every_small_word(self):
        for n in range(8):
            times = set()
            counts = set()
            for bits in product("01", repeat=n):
                w = "".join(bits)
                r = check(w)
                self.assertNotIn(r.age, times)
                times.add(r.age)
                self.assertEqual((r.population & (r.population-1)) == 0, r.expected)
                if r.expected:
                    counts.add(r.candidate)
                    self.assertEqual(r.active, r.candidate)
                else:
                    self.assertEqual(r.active+len(r.tape), r.candidate)
                    self.assertTrue(r.tape)
            self.assertEqual(len(counts), (n+2).bit_length()-1)

    def test_controls(self):
        for n in (0, 1, 6, 11, 29, 62):
            v = controls(n)
            self.assertEqual(len(set(b for b, _, _ in v)), len(v))
            self.assertEqual(len(v), (1 << (bracket(n+2)+1))-2-bracket(n+2))

    def test_layers(self):
        for n in (14, 30, 62):
            self.assertTrue(check("1"*n).expected)
            self.assertFalse(check("1"*(n-1)+"0").expected)
            self.assertFalse(check("1"*(n+1)).expected)

    def test_multiplex(self):
        self.assertEqual(set(toy().values()), set(range(64)))

    def test_slots(self):
        u, v = raw("0101"), raw("0001")
        self.assertEqual([i for i, (a, b) in enumerate(zip(u, v)) if a != b], [28])
        self.assertEqual(raw("")[4], "1")
        with self.assertRaises(ValueError):
            raw("02")
