import unittest

from research.general.branches.branch import INVERSE_EXE
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import WIDTHS
from research.general.orbits.orbits import EXE
from research.tag_relay_apex.overview.tag_relay_apex_message import MESSAGES
from research.tag_relay_apex.siren.tag_relay_apex_siren import (
    INITIAL, PERIOD, appendant, board, controls, observe, replay, source_step,
)


class Siren(unittest.TestCase):
    def test_source(self):
        self.assertEqual(source_step("1000", 0), ("10000000", "10000000"))
        self.assertEqual(source_step("10000000", 1), ("00000110", "0110"))
        for k in range(1, 16):
            self.assertEqual(source_step("0110"*k, k+2), ("0110"*(k+1), "01100110"))
        self.assertEqual(len(controls()[0]), 369)
        self.assertEqual(PERIOD, 17380)

    def test_head_and_selection(self):
        for i in [13, 15, 12, 5, 3, 6, 4, 8]:
            msg = word(MESSAGES[i], 38)
            self.assertEqual(msg[15] == "1", i in {13, 3, 15})
            self.assertEqual(msg[28] == "1", i == 12)
            clamped = msg[:15] + "0" + msg[16:]
            self.assertEqual(appendant(msg) != appendant(clamped), i == 15)

    def test_invalid_intervention(self):
        with self.assertRaises(ValueError):
            replay("10", lost=[3])
        with self.assertRaises(ValueError):
            replay("1", lost=[1])
        with self.assertRaises(ValueError):
            replay("1", suppress=True, lost=[4])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_common_setup(self):
        prefixes = set()
        for w, i in INITIAL.items():
            prefixes.add(board(i, 5).data[:-WIDTHS[i]])
            _, rows, last = replay(w, 5, right="10101", left="110")
            self.assertEqual([r[5] for r in rows], list("00011" if w == "1" else "00000"))
            if w == "10":
                self.assertEqual([r[0] for r in rows], [3, 6, 3, 6, 3])
                self.assertEqual(last, "000010000000")
        self.assertEqual(len(prefixes), 1)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_loss_and_source_clamp(self):
        _, rows, bits = replay("1", 6, lost=[3, 4])
        self.assertEqual([r[0] for r in rows], [13, 15, 12, 5, 5, 5])
        self.assertEqual([r[4] for r in rows[3:]], ["0110"]*3)
        self.assertEqual([r[5] for r in rows[3:]], ["0", "0", "1"])
        self.assertEqual(bits, "0110"*4)
        _, suppressed, last = replay("1", 6, suppress=True)
        self.assertEqual([r[0] for r in suppressed], [13, 15, 4, 8, 8, 8])
        self.assertEqual(suppressed[2][1], "0000")
        self.assertEqual(last, "")

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build orbit_fast and preload_fast")
    def test_unclocked(self):
        self.assertEqual(observe(13, 5), (54249, 71629))
        self.assertEqual(observe(13, 5, flips=[(54206, -876)]), (71629,))
        self.assertEqual(observe(13, 5, flips=[(34372, 180)]), ())
        self.assertEqual(observe(3, 5), ())


if __name__ == "__main__":
    unittest.main()
