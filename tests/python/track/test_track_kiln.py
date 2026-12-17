from itertools import product
import unittest

from research.track.kiln.track_kiln_masks import derive
from research.track.kiln.track_kiln import (
    MASKS, PITCH, answer, board, check, end_source, feed, gap, replay, small, trial,
)


class KilnTests(unittest.TestCase):
    def test_masks(self):
        self.assertEqual(derive(), MASKS)

    def test_literal_data(self):
        for make, width, start in ((small, 68, 44), (board, PITCH, 123)):
            w = "101101001"
            x, z = make(w), make("0"*len(w))
            expected = {width*i+start+j for i, a in enumerate(w) if a == "1" for j in range(2)}
            self.assertEqual(len(x.data), width*len(w))
            self.assertEqual({j for j in range(-10, len(x.data)+10) if x[j] != z[j]}, expected)
            self.assertEqual((x[-1], x[len(x.data)]), (0, 0))

    def test_small_arbitrary_lengths(self):
        for n in range(7):
            for a in product("01", repeat=n):
                visits = replay("".join(a), short=True, payload="1101", backend="python")
                self.assertEqual([len(v.tape) for v in visits], [8*n, 12*n, 8*((n+1)//2)])
                self.assertEqual(visits[-1].pops, 20*n)

    def test_odd_lengths(self):
        for n in (1, 3, 5, 7):
            for a in product("01", repeat=n):
                w = "".join(a)
                visits = replay(w, backend="python")
                v = w[::2]
                picked = w[2::4]
                self.assertEqual([r.tick for r in visits], [0, 17, 30, 59, 77])
                self.assertEqual(len(visits[3].tape), 12*len(v)+8*v.count("1"))
                self.assertEqual(len(visits[4].tape), 8*(len(picked)+picked.count("1")))

    def test_all_contact_cases(self):
        check()

    def test_nine(self):
        for a, b in product((0, 1), repeat=2):
            w = f"00{a}000{b}00"
            pops, _, _, value = end_source(w)
            self.assertEqual(pops, 320+28*(a+b))
            self.assertEqual(value, answer(a, b))
            rows = trial(w, 2)
            self.assertEqual(rows[0][:2], (77, 426))
            self.assertEqual(rows[1][:2], (77, 1106))
            self.assertEqual(rows[-2][:2], (501, 966))
            self.assertEqual(rows[-1], (592, 932, value))
        self.assertEqual(feed("000000100", 2, "100")[-1], "00")
        self.assertEqual(gap()[1], "01")

    def test_wider_context(self):
        w = "1111111111"+"1000011"
        self.assertEqual(end_source(w)[-1], trial(w, 10, backend="python")[-1][-1])
        # A longer tail leaves the local cone unchanged.
        self.assertEqual(trial(w+"101100", 10), trial(w, 10))

    def test_preconditions(self):
        for w in ("", "00", "10x"):
            with self.assertRaises(ValueError):
                replay(w)
        with self.assertRaises(ValueError):
            replay("010", payload="00")
        with self.assertRaises(ValueError):
            trial("0"*9, 1)
        with self.assertRaises(ValueError):
            trial("1"*9, 2)
        # This prefix contributes one earlier retained letter.
        with self.assertRaises(ValueError):
            end_source("0"*13)


if __name__ == "__main__":
    unittest.main()
