"""A variable-length block with one retained trailing bit."""

from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll_east.strike_grid_block.penta_toll_east_strike_grid_block import (
    PACKETS, PHASE, TAILS, bits, flight, occupied_packet, replay,
)


class StrikeGridBlock(unittest.TestCase):
    def test_all_landings(self):
        for key in TAILS:
            for label in range(5):
                first, second, last = flight(label, key)
                self.assertEqual(first == 0, label == 1)
                self.assertEqual(second == 0, label == 1)
                held = (key[1], None, key[2], "0", "1")[label]
                self.assertEqual(last, PHASE[occupied_packet(key[0], held)])
        with self.assertRaises(ValueError):
            replay("", "0", gate="1")

    def test_full_packet(self):
        labels = set()
        for head, tail in product("01", repeat=2):
            i = occupied_packet(head, tail)
            labels.add(i)
            word = bits(PACKETS[i], 8)
            self.assertEqual((word[7], word[3]), (head, tail))
            self.assertTrue(word[7] == "1" or word[2] == "0")
        self.assertEqual(labels, {1, 2, 3, 4})
        blank = bits(PACKETS[occupied_packet("0", None)], 8)
        self.assertEqual((blank[7], blank[2]), ("0", "1"))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_write(self):
        a = replay("1", "01", 6)[1]
        tail = str(a[1].raw)
        self.assertEqual([s.before for s in a], [
            "1", "11", "01"+tail, "1"+tail, tail, "11" if tail == "1" else "",
        ])
        self.assertEqual(a[-1].pulse, tail == "0")
        b = replay("0", "01", 4)[1]
        self.assertEqual([s.pulse for s in b], [False, True, True, True])
        c = replay("1", "01", 6, gate="11")[1]
        self.assertEqual([s.before for s in c], ["1", "11", "011", "11", "1", "11"])
        self.assertFalse(any(s.pulse for s in c))


if __name__ == "__main__":
    unittest.main()
