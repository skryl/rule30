"""Exact FIFO head/append checks for long words and the two terminal outcomes."""

from hashlib import sha256
from itertools import product
import unittest

from research.general.branches.branch import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta_toll_east.strike_grid_append.penta_toll_east_strike_grid_append import (
    PHASE, PLATE_START, PLATE_WIDTH, launch_phase, leap, packet, plate, pop, program, replay, tick,
)


class StrikeGridAppend(unittest.TestCase):
    def test_law(self):
        # Exhaust every prefix and every flag update to length eight.
        for n in range(9):
            for letters in product("01", repeat=n):
                word = "".join(letters)
                q, seen = word, False
                for k in range(n):
                    self.assertEqual(q[0], word[k])
                    self.assertEqual(seen, "1" in word[:k])
                    self.assertEqual(q, word[k:]+("11" if seen else ""))
                    seen, q = pop(seen, q)
                if "1" in word:
                    self.assertEqual((seen, q), (True, "11"))
                    self.assertEqual(pop(seen, q), (True, "1"))
                    self.assertEqual(pop(True, "1"), (True, "11"))
                else:
                    self.assertEqual((seen, q), (False, ""))
                    self.assertEqual(pop(seen, q), (False, ""))

    def test_tag(self):
        for n in (1, 3, 5, 7, 9):
            for letters in product("01", repeat=n):
                word = "".join(letters)
                ones = [j for j, v in enumerate(word) if v == "1"]
                if ones and (ones[0]%2 or any(j%2 == 0 for j in ones[1:])):
                    continue
                tag = queue = word
                flag = False
                for k in range(n+8):
                    if tag:
                        tag = tag[1:]+("11" if k%2 == 0 and tag[0] == "1" else "")
                    flag, queue = pop(flag, queue)
                    self.assertEqual(tag, queue)

    def test_cyclic(self):
        for n in range(10):
            for letters in product("01", repeat=n):
                word = "".join(letters)
                count = word[::2].count("1")
                tape = word
                for k in range(n+9):
                    if k <= n:
                        expected = word[k:]+"11"*word[:k:2].count("1")
                    else:
                        delta = (1 if n % 2 == 0 else -1) if (k-n) % 2 else 0
                        expected = "1"*(2*count+delta) if count else ""
                    self.assertEqual(tape, expected)
                    self.assertEqual(not tape, k >= n and not count)
                    tape = tick(k, tape)
        with self.assertRaises(ValueError):
            replay("", append=False, cyclic=True)

    def test_packets(self):
        for flag in (False, True):
            for command in "01":
                target = packet(command, flag, True)
                first, second, last = launch_phase(3+flag, command, True)
                self.assertNotEqual(first, 0)
                self.assertNotEqual(second, 0)
                self.assertEqual(last, PHASE[target])
            for append, destinations in ((True, (0, 1)), (False, (3, 4))):
                last = launch_phase(3+flag, "E", append)[2]
                self.assertEqual(last, PHASE[destinations[flag]])
        self.assertEqual(program("0101"), "101E")
        self.assertEqual(program("1101"), "101E")
        self.assertEqual(program("1101", append=False), "10E")
        self.assertEqual(program(""), "")
        self.assertEqual(leap(69556), -8)
        self.assertEqual(leap(593844), -8)
        self.assertEqual(leap(593845), 593853)
        with self.assertRaises(ValueError):
            replay("1", data="1", moving=True)
        with self.assertRaises(ValueError):
            program("", append=False)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_positive(self):
        a = replay("1", 2, positive=True)[1]
        b = replay("0", 2, positive=True)[1]
        self.assertEqual([s.pulse for s in a], [False, True])
        self.assertEqual([s.pulse for s in b], [False, False])
        self.assertEqual([s.tape for s in a], ["1", "11"])
        self.assertEqual([s.tape for s in b], ["0", ""])

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_cyclic_orbits(self):
        a = replay("01", 3, cyclic=True)[1]
        self.assertEqual([s.tape for s in a], ["01", "1", ""])
        self.assertTrue(a[-1].pulse)
        b = replay("101", 4, cyclic=True)[1]
        self.assertEqual([s.tape for s in b], ["101", "0111", "111", "1111"])
        self.assertEqual(b[-1].queue, "11")
        self.assertFalse(any(s.pulse for s in b))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_plate(self):
        word = plate()
        self.assertEqual(len(word), PLATE_WIDTH)
        self.assertEqual(PLATE_START+PLATE_WIDTH, 8)
        self.assertEqual(sha256(word.encode()).hexdigest(),
                         "64426fbaf40306c2c1034f338e0e1597c3470d500ce254600bf4e387d3f1edc1")

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_one_cell(self):
        # Same program 0E followed by R forever. Only startup site 7 differs.
        a = replay("00", scan=True)[1]
        b = replay("10", moving=True)[1]
        self.assertEqual([s.queue for s in a], ["00", "0", "", ""])
        self.assertEqual([s.pulse for s in a], [False, False, True, True])
        self.assertEqual([s.queue for s in b], ["10", "011", "11", "1"])
        self.assertEqual([s.saved for s in b], [False, True, True, True])
        self.assertFalse(any(s.pulse for s in b))

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "make orbit_fast preload_fast")
    def test_interior(self):
        a = replay("010", data="011")[1]
        self.assertEqual([s.queue for s in a], ["010", "10", "011", "11", "1"])
        self.assertFalse(any(s.pulse for s in a))
        b = replay("010", append=False)[1]
        self.assertEqual([s.queue for s in b], ["010", "10", "0", ""])
        self.assertTrue(b[-1].pulse)


if __name__ == "__main__":
    unittest.main()
