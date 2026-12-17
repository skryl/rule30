import unittest
from itertools import product

from research.general.branches.branch import INVERSE_EXE
from research.forward_loom.b75_quartet.forward_loom_b75_quartet import MARK, UNIT, alignment, kind, replay, tape, update
from research.general.orbits.orbits import EXE
from research.track_chime.overview.track_chime import delay, highs


class Quartet(unittest.TestCase):
    def test_domain(self):
        for value in ("", "1x"):
            with self.assertRaises(ValueError):
                replay(value)
        with self.assertRaises(ValueError):
            replay("1", start=4)
        with self.assertRaises(ValueError):
            replay("1", slot=-1)
        with self.assertRaises(ValueError):
            replay("00", short=True)
        with self.assertRaises(ValueError):
            tape((4,))

    def test_aligned_highs(self):
        for word, expected in (("0", 30), ("000", 110), ("00000", 190), ("00100", None)):
            correction = alignment(word)
            self.assertLess(correction, 35*UNIT)
            self.assertEqual(correction % 35, delay(word))
            match, state = None, 0
            for command, date in highs("00100", word, 1200):
                slot, offset = divmod(date+correction, UNIT)
                self.assertEqual(offset, 0)
                state, hit = update(state, kind(slot), True)
                if hit:
                    match = command
                    break
            self.assertEqual(match, expected)

    def test_overlaps(self):
        for modes in product(range(4), repeat=6):
            m = 0
            for k, mode in enumerate(modes):
                self.assertEqual(update(m, mode, False), (m, False))
                m, hit = update(m, mode, True)
                self.assertEqual(hit, k >= 3 and modes[k-3] in (1, 2)
                                 and modes[k-2:k+1] == (3, 2, 3))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_all_apertures(self):
        for slot, m, event in product((0, 1, 17, 27), range(4), "01"):
            _, observed, _ = replay(event, start=m, slot=slot, right="1011",
                                    short=True, scan=True)
            self.assertEqual(observed, (MARK,) if (slot, m, event) == (1, 3, "1") else ())

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_full_return(self):
        for event in "01":
            _, observed, end = replay(event, start=3, slot=1, right="1101")
            self.assertEqual(observed, (MARK,) if event == "1" else ())
            self.assertEqual(end, 2 if event == "1" else 3)


if __name__ == "__main__":
    unittest.main()
