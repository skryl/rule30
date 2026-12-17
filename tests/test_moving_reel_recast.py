import unittest

from research.moving_reel.ballot.moving_reel_ballot import encode
from research.moving_reel.recast.moving_reel_recast import deck, replay, source
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import words


class RecastTests(unittest.TestCase):
    def test_shift(self):
        for register in words(8):
            for site in (0, 1, 3, 17):
                slots = deck(register, site)
                self.assertLessEqual(len(slots), len(register)+3*max(1, len(register).bit_length()))
                if register and len(register) % 2 == 0:
                    self.assertEqual(slots, "."+deck(register[::2], site))

    def test_all_candidates(self):
        self.assertEqual(deck("10000000100000001000", 1), "..1111..01.")

    def test_short_words(self):
        for register in words(3):
            if register:
                for site in (0, 1):
                    result = replay(register, site, backend="python", diagnose=True)
                    expected = source(register, "01101")[1]
                    self.assertEqual(result.live_word or result.diagnostic_word, expected)
                    self.assertEqual(result.first is None, (expected+"00")[site] == "1")

    def test_literal(self):
        a = replay("10000000100000001000", 1, full=True)
        b = replay("10000000000000001000", 1, diagnose=True)
        self.assertEqual((a.first, a.delivery, a.live_word, a.diagnostic_word), (None, 429, "111", None))
        self.assertEqual((b.first, b.live_word, b.diagnostic_word), (449, None, "101"))

    def test_suffix(self):
        slots = deck("10000000100000001000", 1)
        z = encode(slots)
        for k in range(3, len(slots)+1):
            target = encode(slots[k:])
            lo = -300-143*(len(slots)-k)
            _, row = sample(z, [(143*k, lo, 6-lo)])
            self.assertEqual(row[0], "".join(str(target[i]) for i in range(lo, 6)))

    @unittest.skipUnless(EXE.is_file(), "needs make orbit_fast")
    def test_long_word(self):
        v = "10011001"*4+"0"
        register = "0".join(v)
        self.assertEqual(replay(register, 0).live_word, v)

    def test_addresses(self):
        z = encode(deck("10000000100000001000", 1))
        for i in range(3):
            slot = 3+i
            windows = [(143*k+132, 3, 3) for k in range(slot+1)]
            _, before = sample(z, windows)
            _, after = sample(z, windows, flip=(0, -129-143*slot))
            self.assertEqual(before[:-1], after[:-1])
            self.assertEqual((before[-1], after[-1]), ("101", "001"))

    def test_empty(self):
        with self.assertRaises(ValueError):
            source("", "010")
