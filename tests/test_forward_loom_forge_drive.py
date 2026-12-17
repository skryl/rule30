import unittest
from itertools import product

from research.forward_loom.forge.forward_loom_forge import commands
from research.forward_loom.forge_drive.forward_loom_forge_drive import Pair, replay, veto


class TestForgeDrive(unittest.TestCase):
    def test_short_inputs(self):
        for n in range(7):
            for letters in product("01", repeat=n//2):
                w = "".join("0"+b for b in letters)+"0"*(n % 2)
                rounds = 1 if n % 2 else 2
                actual = replay(w, rounds)
                count = rounds*w.count("1")
                source = list(commands(w, n+2*count))
                self.assertEqual([r.packet for r in actual], source[n+1::2])
                self.assertEqual(len(actual), count)

    def test_older_before_newer(self):
        self.assertEqual(replay("01010"), [
            Pair(1699, 0, 1, 6, "11", "0111"),
            Pair(2243, 0, 3, 8, "11", "1111"),
        ])

    def test_repeat_with_vacancies(self):
        rows = replay("010100", 3)
        self.assertEqual([r.record for r in rows], [1, 3]*3)
        self.assertEqual([r.step for r in rows], list(range(7, 18, 2)))
        self.assertEqual([r.site for r in rows], [0, 0, 1632, 1632, 3264, 3264])
        self.assertTrue(all(r.packet == "01" and r.queue == "0101" for r in rows))

    def test_clean_single_bit(self):
        for beat in range(4):
            self.assertEqual(veto("01010", 1, 0, beat), (1648+17*beat, -51+17*beat))
            self.assertEqual(veto("010100", 3, 1, beat), (4096+17*beat, 1645+17*beat))

    def test_invalid(self):
        for w, sweeps in [("10", 1), ("01", 0), ("010", 2), ("0z", 1)]:
            with self.assertRaises(ValueError):
                replay(w, sweeps)
        for i, beat in [(0, 0), (1, 4), (4, 0)]:
            with self.assertRaises(ValueError):
                veto("0100", i, 0, beat)


if __name__ == "__main__":
    unittest.main()
