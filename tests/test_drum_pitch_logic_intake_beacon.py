import unittest

from research.general.branches.branch import INVERSE_EXE
from research.drum.pitch_logic_intake_beacon.drum_pitch_logic_intake_beacon import (
    BLOCKS, MUX, crosscheck, first, install, pattern, replay, site, tick
)
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Row


class BeaconTests(unittest.TestCase):
    def test_short_word(self):
        self.assertEqual(len(pattern(1)), 76)
        self.assertEqual(pattern(1, "python"), pattern(1))
        self.assertEqual(int(pattern(1)[:57][::-1], 2), 0x955623260bb38e)
        self.assertEqual(int(pattern(1)[57:][::-1], 2), 205897)

    def test_mobile_cone_against_local_rule(self):
        row = Row("1010100101100000101101", -10, "011", "110")
        for left in (-17, -2, 18):
            for width in (1, 6, 73):
                actual = list(row.cone(left, left+width, 17))
                word = "".join(map(str, actual[-1][:-1]))
                for start in (0, 7, 17):
                    expected = next((i, line[-1]) for i, line in enumerate(actual)
                                    if i >= start and "".join(map(str, line[:-1])) == word)
                    self.assertEqual(first(row, word, left, 17, start=start), expected)
                    self.assertEqual(first(row, word, left, 17, start=17, write=(left+width, 0)),
                                     (17, 0))
                    self.assertIsNone(first(row, word, left, 17, start=17,
                                            write=(left, 1-int(word[0]))))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_same_station_every_tick(self):
        x = install(MUX, 0, 5)
        self.assertEqual(x.start, site(5)-57*BLOCKS-tick(5))
        self.assertEqual(len(pattern()), 25612)
        for u in range(8):
            y = install(MUX, u, 5)
            self.assertEqual([x.start+i for i, (b, c) in enumerate(zip(x.data, y.data)) if b != c],
                             [j for j, bit in zip((15, 54, 92), f"{u:03b}") if bit == "1"])
            self.assertEqual(replay(MUX, u, 5, right="0011101"), (17862, (MUX >> u) & 1))

    @unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast")
    def test_rewrite_only_the_payload(self):
        for v in (0, 1):
            for j, k in ((0, 0), (0, 1), (3, 21)):
                self.assertEqual(replay(MUX, 1-v, k, write=(j, v)), (tick(k), v))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_independent_scalar_and_early_cutoff(self):
        x = install(0x96, 7, 0)
        self.assertIsNone(first(x, pattern(), site(0)-57*BLOCKS, tick(0)-1))
        self.assertEqual(crosscheck(0x96, 7, 0, "scalar", "11101")[1], (17472, 1))

    def test_invalid(self):
        for k in (-1, 0.25):
            with self.assertRaises(ValueError):
                site(k)
        with self.assertRaises(ValueError):
            pattern(0)
        with self.assertRaises(ValueError):
            install(0, 8, 1)
        with self.assertRaises(ValueError):
            first(Row("0"), "0", 0, 2, start=3)


if __name__ == "__main__":
    unittest.main()
