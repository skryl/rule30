import unittest

from research.compass_bell_seven_sound.rivet_reprise.compass_bell_aperture_seven_sound_rivet_reprise import (
    COMPILED, FUEL, PERIOD, WIDTH, reference, retries, schedule, strip, verify, walk,
)


class Reprise(unittest.TestCase):
    def test_sender(self):
        self.assertEqual(PERIOD, 2**40)
        self.assertEqual(COMPILED.program.rules,
                         ("0110", "0110", "0110", "", "000010000000", "0110",
                          "0110", "", "", "0110", "0110", ""))
        for word in ("", "0", "1", "01011", "11111111"):
            for k in (0, 1, 2, 13, 30):
                with self.subTest(word=word, k=k):
                    p = schedule(word, k, 2)
                    self.assertEqual(p.pop, 12*len(word)+29+4*k)
                    self.assertEqual(p.rank_gap, 2**(36*len(word)+1))
                    self.assertEqual(p.loss, 6101+130*p.launch+2*1677)
                    prior, *train = retries(word, k, 2)
                    self.assertEqual(prior[0], p.pop-4*k-16)
                    self.assertEqual(len(train), k+1)
                    self.assertEqual(train[-1][:2], (p.pop, p.launch))
                    for i in range(1, len(train)):
                        self.assertEqual((train[i][2]-train[i-1][2]) % 13, 3)
                    if k >= 12:
                        self.assertEqual({p for _, _, p in train[:13]}, set(range(13)))

    def test_taps(self):
        self.assertEqual(reference() >> WIDTH, FUEL)
        self.assertEqual(strip("high", 0) ^ strip("low", 0), 1 << (WIDTH+20))
        self.assertEqual(walk(FUEL, 1) >> 25 & 1, 1)
        for j, delta in ((1, 20), (4, 15), (7, 0), (12, -12)):
            q = reference() >> (WIDTH+delta)
            self.assertEqual(q ^ walk(q, 2 << j), 1)
        for mode in ("high", "low", "erase", "first", "second", "twice"):
            self.assertEqual(strip(mode, 98) >> (WIDTH+15) & 1, int(mode != "first"))
        self.assertEqual(strip("high", 869) >> (WIDTH-25) & 1, 1)
        for mode in ("first", "erase", "twice"):
            self.assertEqual(strip(mode, 869) >> (WIDTH-25) & 1, 0)
        self.assertEqual(strip("high", 882) >> (WIDTH-12), strip("erase", 882) >> (WIDTH-12))
        self.assertEqual(strip("high", 882) ^ strip("second", 882), 1 << WIDTH)
        self.assertEqual(strip("erase", 882) ^ strip("twice", 882), 1 << WIDTH)

    def test_outcomes(self):
        for mode, loss in (("high", 127469), ("low", None), ("first", 124596),
                           ("second", None), ("erase", 127508), ("twice", None)):
            with self.subTest(mode=mode):
                self.assertEqual(verify(mode), loss)

    def test_invalid(self):
        for args in (("10", -1), ("0", 0, -1), ("12", 0)):
            with self.assertRaises(ValueError):
                schedule(*args)
        with self.assertRaises(ValueError):
            strip("unknown")


if __name__ == "__main__":
    unittest.main()
