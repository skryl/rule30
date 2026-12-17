from unittest import TestCase, skipUnless

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import VERTICAL
from research.moving_reel.fixed.moving_reel_fixed import (CLEAR, COPY, LENGTH, MASK, OPEN, date, end, match,
                               pattern, replay)
from research.moving_reel.station.moving_reel_station import PERIOD, WORDS, step
from research.general.orbits.orbits import EXE


class MovingReelFixed(TestCase):
    def test_delay_maps(self):
        for n in (0, 3, 17):
            for i in range(8):
                bits = f"{i:03b}"
                result = step(bits)[0]
                active = []
                for k, f in enumerate((MASK,)*(8+n)+(OPEN,)+(COPY,)*8+(CLEAR,)*2):
                    bits = WORDS[int(f[WORDS.index(step(bits))])]
                    if bits[0] == "1":
                        active.append(k)
                self.assertEqual(active, list(range(n+8, n+17)) if result == "1" else [])
            self.assertLess(date(n)+LENGTH, end(n))

    def test_word_match(self):
        self.assertEqual(match("00001", "00"), (0, 1, 2))
        with self.assertRaises(ValueError):
            match("01", "1")

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_every_contact(self):
        s = pattern("auto")
        self.assertEqual(len(s), LENGTH)
        self.assertEqual(match(s, VERTICAL), tuple(k*PERIOD for k in range(9)))

    @skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_all_ticks(self):
        a = replay("01101", full=False)
        b = replay("11101", full=False)
        self.assertEqual((a.triple, a.answer, a.starts), ("111", 0, (210344,)))
        self.assertEqual((b.triple, b.answer, b.starts), ("011", 1, ()))
